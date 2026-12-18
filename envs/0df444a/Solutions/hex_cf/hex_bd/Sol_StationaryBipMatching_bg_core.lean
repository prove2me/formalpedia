-- Prove2me | solution 1 for StationaryBipMatching.bg_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:42:35.319166+00:00
-- url     : https://prove2.me/submissions/59da777b-a410-4a54-98c4-9d57081a2683

import Theorems.hex_f7.hex_77.Thm_StationaryBipMatching_bg_dynkin
import Theorems.hex_d5.hex_64.Thm_StationaryBipMatching_cmp_test_function

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

open StationaryBipMatching DynStochMatching.Reward

namespace P37Core

lemma cands_nonneg {m k : ℕ} (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) :
    ∀ r ∈ M.bgCands x ε ε' j, 0 ≤ r := by
  intro r hr
  unfold Market.bgCands at hr
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at hr
  rcases hr.1 with h | ⟨i, -, rfl⟩
  · exact h.ge
  · exact M.reward_nonneg i j

lemma rStar_nonneg {m k : ℕ} (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) :
    0 ≤ M.rStar x ε ε' j := by
  unfold Market.rStar Market.bgRef
  split_ifs with h
  · exact cands_nonneg M x ε ε' j _ (Finset.min'_mem _ h)
  · exact le_rfl

lemma kept_ref {m k : ℕ} (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (i : Fin m) (j : Fin k)
    (h : M.bgKept x ε ε' i j) : M.rStar x ε ε' j ≤ M.reward i j := by
  obtain ⟨r, hr, h1, -⟩ := h
  simp [Market.rStar, hr, h1]

end P37Core

open P37Core in
theorem solution : ∃ ζ₀ δ : ℝ, 0 < ζ₀ ∧ 0 < δ ∧
    ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k) (ε ε' : ℝ), M.onFeasible x →
      0 < ε → ε < 1 / 10 → 0 < ε' → ε' < δ →
      ((((1 - 1 / Real.exp 1 + ζ₀) * ∑ j, M.onRate j * M.rStar x ε ε' j) : ℝ) : EReal) ≤
        M.gain (rulePolicy M (M.bgRule x ε ε')) := by
  obtain ⟨ζ₀, δ, hζ₀, hδ, T⟩ := cmp_test_function
  refine ⟨ζ₀, min δ (1 / 2), hζ₀, lt_min hδ (by norm_num), ?_⟩
  intro m k M x ε ε' hf hε hε1 hε' hd
  set E := M.bgKept x ε ε' with hE
  set r := M.rStar x ε ε' with hr
  set w : Fin k → ℝ := fun j => M.onRate j * r j with hw
  set c := (1 - 1 / Real.exp 1 + ζ₀) * ∑ j, w j with hc
  have hd1 : ε' < δ := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : ε' < 1 / 2 := lt_of_lt_of_le hd (min_le_right _ _)
  have hT := T m k M.offRate M.patience M.onRate w E x.edge x.abandon ε' M.offRate_pos
    M.patience_pos M.onRate_pos
    (fun j => mul_nonneg (M.onRate_pos j).le (rStar_nonneg M x ε ε' j)) hε' hd1
    hf.1.2.2.1 hf.1.2.2.2
    (fun i => by
      rw [← hf.1.1 i]
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j => E i j) Finset.univ)
        (fun j _ _ => hf.1.2.2.1 i j)
      linarith)
    (fun j H => le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ H)
        (fun i _ _ => hf.1.2.2.1 i j)) (hf.1.2.1 j H))
    (fun i j hij => by
      obtain ⟨_, -, -, -, hp⟩ := hij
      refine ⟨?_, hf.2 i j⟩
      have hxa : 0 ≤ x.abandon i / M.patience i := div_nonneg (hf.1.2.2.2 i) (M.patience_pos i).le
      rcases hxa.eq_or_lt with h0 | h0
      · rw [← h0]; simp
        exact div_nonneg (hf.1.2.2.1 i j) (M.onRate_pos j).le
      · unfold Market.pOn at hp
        rw [le_div_iff₀ h0] at hp
        exact hp)
    (fun j hj => by
      have href : ∃ r', M.bgRef x ε ε' j = some r' := by
        rcases hj with ⟨i, r', h, -⟩ | hj
        · exact ⟨r', h⟩
        · cases h : M.bgRef x ε ε' j with
          | none =>
            exfalso
            have : r j = 0 := by simp [hr, Market.rStar, h]
            simp [hw, this] at hj
          | some r' => exact ⟨r', rfl⟩
      obtain ⟨r', h⟩ := href
      have hne : (M.bgCands x ε ε' j).Nonempty := by
        by_contra hn; simp [Market.bgRef, hn] at h
      have hr' : r' = (M.bgCands x ε ε' j).min' hne := by
        simp only [Market.bgRef, dif_pos hne, Option.some.injEq] at h; exact h.symm
      have hmem := Finset.min'_mem _ hne
      rw [← hr'] at hmem
      unfold Market.bgCands at hmem
      rw [Finset.mem_filter] at hmem
      have hset : Finset.univ.filter (fun i => E i j) = Finset.univ.filter (fun i =>
          r' ≤ M.reward i j ∧ M.reward i j ≤ r' * (1 + ε) ∧ 1 - ε' ≤ M.pOn x i j) := by
        apply Finset.filter_congr
        intro i _
        simp only [hE, Market.bgKept, h, Option.some.injEq]
        constructor
        · rintro ⟨r'', rfl, h1⟩; exact h1
        · intro h1; exact ⟨r', rfl, h1⟩
      rw [hset]
      exact hmem.2.2.ge)
  have key : ∀ η : ℝ, 0 < η → (((c - η : ℝ)) : EReal) ≤ M.gain (rulePolicy M (M.bgRule x ε ε')) := by
    intro η hη
    obtain ⟨n, W, C, hW, hWb, hG⟩ := hT η hη
    exact bg_dynkin M E r (rStar_nonneg M x ε ε') (kept_ref M x ε ε') n W C c η hW hWb hG
  apply le_of_forall_lt
  intro z hz
  induction z using EReal.rec with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe _) (key 1 one_pos)
  | top => exact absurd hz (not_top_lt)
  | coe z =>
    have hz' : z < c := EReal.coe_lt_coe_iff.1 hz
    refine lt_of_lt_of_le ?_ (key ((c - z) / 2) (by linarith))
    exact EReal.coe_lt_coe_iff.2 (by linarith)
