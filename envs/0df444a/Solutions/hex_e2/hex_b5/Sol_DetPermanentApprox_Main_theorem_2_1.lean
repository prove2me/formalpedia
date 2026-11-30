-- Prove2me | solution 1 for DetPermanentApprox.Main.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:36:32.651197+00:00
-- url     : https://prove2.me/submissions/a47f98b1-6283-4f6e-94b7-0011762bfe00

import Mathlib
import Definitions.hex_08.hex_b2.Def_DetPermanentApprox_Main_Matchings
import Theorems.hex_42.hex_9a.Thm_DetPermanentApprox_Main_lemma_2_3
import Theorems.hex_21.hex_88.Thm_DetPermanentApprox_Main_lemma_2_4
-- ===== part: lib =====

open scoped BigOperators

namespace DetPermanentApprox.Main
namespace INTERP

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Classical in
theorem Z_eq_sum (G : Graph V E) (w : E → ℝ) :
    Z G w = ∑ M : Matching G, matchingWeight G w M := by
  unfold Z MaxEntOCRS.partitionFn MaxEntOCRS.mdWeight
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun M => by simp) (fun M => ∏ e ∈ M, w e)

end INTERP
end DetPermanentApprox.Main

namespace DetPermanentApprox.Main
namespace INTERP

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

theorem incident_inl (i : Fin n) (e : Support A) :
    Incident (supportGraph A) (Sum.inl i) e ↔ e.val.1 = i := by
  simp [Incident, supportGraph, eq_comm]

theorem incident_inr (j : Fin n) (e : Support A) :
    Incident (supportGraph A) (Sum.inr j) e ↔ e.val.2 = j := by
  simp [Incident, supportGraph, eq_comm]

theorem row_inj (M : Matching (supportGraph A)) {e f : Support A} (he : e ∈ M.val)
    (hf : f ∈ M.val) (h : e.val.1 = f.val.1) : e = f := by
  by_contra hne
  have := M.2 e he f hf hne (Sum.inl e.val.1) ((incident_inl A _ e).2 rfl)
  exact this ((incident_inl A _ f).2 h.symm)

theorem col_inj (M : Matching (supportGraph A)) {e f : Support A} (he : e ∈ M.val)
    (hf : f ∈ M.val) (h : e.val.2 = f.val.2) : e = f := by
  by_contra hne
  have := M.2 e he f hf hne (Sum.inr e.val.2) ((incident_inr A _ e).2 rfl)
  exact this ((incident_inr A _ f).2 h.symm)

theorem card_le (M : Matching (supportGraph A)) : M.val.card ≤ n := by
  have h := Finset.card_le_card_of_injOn (fun e : Support A => e.val.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun e he f hf h => row_inj A M he hf h)
  simpa using h

theorem col_surj (M : Matching (supportGraph A)) (hM : M.val.card = n) (j : Fin n) :
    ∃ e ∈ M.val, e.val.2 = j := by
  have hc : (M.val.image fun e : Support A => e.val.2).card = n := by
    rw [Finset.card_image_of_injOn (fun e he f hf h => col_inj A M he hf h), hM]
  have hu : (M.val.image fun e : Support A => e.val.2) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hc)
  have : j ∈ (M.val.image fun e : Support A => e.val.2) := by rw [hu]; exact Finset.mem_univ _
  simpa using this

theorem exists_perm (M : Matching (supportGraph A)) (hM : M.val.card = n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ e ∈ M.val, τ e.val.2 = e.val.1 := by
  choose g hg using col_surj A M hM
  let τ : Fin n → Fin n := fun j => (g j).val.1
  have hinj : Function.Injective τ := by
    intro j j' h
    have := row_inj A M (hg j).1 (hg j').1 h
    rw [← (hg j).2, ← (hg j').2, this]
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj), fun e he => ?_⟩
  show (g e.val.2).val.1 = e.val.1
  have := col_inj A M (hg e.val.2).1 he (hg e.val.2).2
  rw [this]

open Classical in
noncomputable def permOf (M : Matching (supportGraph A)) : Equiv.Perm (Fin n) :=
  if h : M.val.card = n then Classical.choose (exists_perm A M h) else 1

theorem permOf_spec (M : Matching (supportGraph A)) (hM : M.val.card = n) :
    ∀ e ∈ M.val, permOf A M e.val.2 = e.val.1 := by
  unfold permOf; rw [dif_pos hM]; exact Classical.choose_spec (exists_perm A M hM)

theorem weight_eq_perm (M : Matching (supportGraph A)) (hM : M.val.card = n) :
    matchingWeight (supportGraph A) (supportWeights A) M =
      ∏ j, A (permOf A M j) j := by
  unfold matchingWeight supportWeights
  refine Finset.prod_bij (fun e _ => e.val.2) (fun _ _ => Finset.mem_univ _)
    (fun e he f hf h => col_inj A M he hf h) (fun j _ => ?_) (fun e he => ?_)
  · obtain ⟨e, he, rfl⟩ := col_surj A M hM j; exact ⟨e, he, rfl⟩
  · rw [permOf_spec A M hM e he]

theorem permOf_inj (M N : Matching (supportGraph A)) (hM : M.val.card = n) (hN : N.val.card = n)
    (h : permOf A M = permOf A N) : M = N := by
  have key : ∀ (M N : Matching (supportGraph A)), M.val.card = n → N.val.card = n →
      permOf A M = permOf A N → M.val ⊆ N.val := by
    intro M N hM hN h e he
    obtain ⟨f, hf, hfe⟩ := col_surj A N hN e.val.2
    have h1 := permOf_spec A N hN f hf
    have h2 := permOf_spec A M hM e he
    rw [h] at h2
    rw [hfe] at h1
    have : f = e := Subtype.ext (Prod.ext (by rw [← h1, h2]) hfe)
    rw [← this]; exact hf
  exact Subtype.ext (Finset.Subset.antisymm (key M N hM hN h) (key N M hN hM h.symm))

theorem sum_perfect_le (hA : ∀ i j, 0 ≤ A i j) :
    ∑ M ∈ (Finset.univ.filter fun M : Matching (supportGraph A) => M.val.card = n),
      matchingWeight (supportGraph A) (supportWeights A) M ≤ A.permanent := by
  rw [Matrix.permanent]
  calc ∑ M ∈ (Finset.univ.filter fun M : Matching (supportGraph A) => M.val.card = n),
        matchingWeight (supportGraph A) (supportWeights A) M
      = ∑ M ∈ (Finset.univ.filter fun M : Matching (supportGraph A) => M.val.card = n),
          ∏ j, A (permOf A M j) j := by
        refine Finset.sum_congr rfl (fun M hM => ?_)
        exact weight_eq_perm A M (Finset.mem_filter.mp hM).2
    _ = ∑ σ ∈ (Finset.univ.filter fun M : Matching (supportGraph A) => M.val.card = n).image
          (permOf A), ∏ j, A (σ j) j := by
        rw [Finset.sum_image]
        intro M hM N hN h
        exact permOf_inj A M N (Finset.mem_filter.mp hM).2 (Finset.mem_filter.mp hN).2 h
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ j, A (σ j) j :=
        Finset.sum_le_univ_sum_of_nonneg (fun σ => Finset.prod_nonneg (fun j _ => hA _ _))

end INTERP
end DetPermanentApprox.Main

set_option linter.unusedSectionVars false
namespace DetPermanentApprox.Main
namespace INTERP

section general
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def emptyMatching (G : Graph V E) : Matching G := ⟨∅, by intro e he; simp at he⟩

theorem matchingWeight_nonneg (G : Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (M : Matching G) : 0 ≤ matchingWeight G w M :=
  Finset.prod_nonneg (fun e _ => hw e)

theorem one_le_Z (G : Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) : 1 ≤ Z G w := by
  rw [Z_eq_sum]
  have := Finset.single_le_sum (f := fun M => matchingWeight G w M)
    (fun M _ => matchingWeight_nonneg G w hw M) (Finset.mem_univ (emptyMatching G))
  simpa [matchingWeight, emptyMatching] using this

theorem negMulLog_le_one_sub (x : ℝ) (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · unfold Real.negMulLog
    have := Real.one_sub_inv_le_log_of_pos hx
    have h2 : x * (1 - x⁻¹) ≤ x * Real.log x := mul_le_mul_of_nonneg_left this hx.le
    rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at h2
    linarith

theorem freeEnergy_le (G : Graph V E) (w : E → ℝ) (ν : Matching G → ℝ)
    (hν : ν ∈ OAI.MatchingEntropy.probabilitySimplex (Matching G)) :
    freeEnergy G w ν ≤ (Fintype.card (Matching G) : ℝ) +
      ∑ M, |Real.log (matchingWeight G w M)| := by
  unfold freeEnergy OAI.MatchingEntropy.entropy
  have h1 : ∑ M, Real.negMulLog (ν M) ≤ (Fintype.card (Matching G) : ℝ) := by
    calc ∑ M, Real.negMulLog (ν M) ≤ ∑ M : Matching G, (1 : ℝ) :=
          Finset.sum_le_sum (fun M _ => (negMulLog_le_one_sub _ (hν.1 M)).trans (by linarith [hν.1 M]))
      _ = _ := by simp
  have h2 : ∑ M, ν M * Real.log (matchingWeight G w M) ≤
      ∑ M, |Real.log (matchingWeight G w M)| := by
    refine Finset.sum_le_sum (fun M _ => ?_)
    have hle : ν M ≤ 1 := by
      have := Finset.single_le_sum (f := ν) (fun M _ => hν.1 M) (Finset.mem_univ M)
      rw [hν.2] at this; exact this
    calc ν M * Real.log (matchingWeight G w M) ≤ ν M * |Real.log (matchingWeight G w M)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hν.1 M)
      _ ≤ 1 * |Real.log (matchingWeight G w M)| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = _ := one_mul _
  linarith

theorem bddAbove_freeEnergy (G : Graph V E) (w : E → ℝ) (t : ℝ) :
    BddAbove (freeEnergy G w '' matchingLaws G t) := by
  refine ⟨(Fintype.card (Matching G) : ℝ) + ∑ M, |Real.log (matchingWeight G w M)|, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  exact freeEnergy_le G w ν hν.1

end general

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

theorem fieldWeights_const (Λ : ℝ) (e : Support A) :
    fieldWeights (supportGraph A) (supportWeights A) (fun _ => Λ) e =
      supportWeights A e * Real.exp (2 * Λ) := by
  unfold fieldWeights
  congr 2
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((supportGraph A).ends e).toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ ((supportGraph A).loopless e)
  rw [this]; norm_num

theorem Z_scale_le (hA : ∀ i j, 0 ≤ A i j) (hn : 1 ≤ n) (c : ℝ) (hc : 1 ≤ c) :
    Z (supportGraph A) (fun e => supportWeights A e * c) ≤
      c ^ n * A.permanent + c ^ (n - 1) * Z (supportGraph A) (supportWeights A) := by
  have hw : ∀ e, 0 ≤ supportWeights A e := fun e => hA _ _
  rw [Z_eq_sum, Z_eq_sum]
  have hterm : ∀ M : Matching (supportGraph A),
      matchingWeight (supportGraph A) (fun e => supportWeights A e * c) M =
        c ^ M.val.card * matchingWeight (supportGraph A) (supportWeights A) M := by
    intro M; unfold matchingWeight
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun M : Matching (supportGraph A) => M.val.card = n)]
  have h1 : ∑ M ∈ Finset.univ.filter (fun M : Matching (supportGraph A) => M.val.card = n),
      c ^ M.val.card * matchingWeight (supportGraph A) (supportWeights A) M ≤
      c ^ n * A.permanent := by
    rw [Finset.sum_congr rfl (g := fun M => c ^ n *
      matchingWeight (supportGraph A) (supportWeights A) M)
      (fun M hM => by rw [(Finset.mem_filter.mp hM).2]), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_perfect_le A hA) (by positivity)
  have h2 : ∑ M ∈ Finset.univ.filter (fun M : Matching (supportGraph A) => ¬ M.val.card = n),
      c ^ M.val.card * matchingWeight (supportGraph A) (supportWeights A) M ≤
      c ^ (n - 1) * ∑ M, matchingWeight (supportGraph A) (supportWeights A) M := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ M ∈ Finset.univ.filter (fun M : Matching (supportGraph A) => ¬ M.val.card = n),
          c ^ (n - 1) * matchingWeight (supportGraph A) (supportWeights A) M := by
          refine Finset.sum_le_sum (fun M hM => ?_)
          have hlt : M.val.card ≤ n - 1 := by
            have := card_le A M; have := (Finset.mem_filter.mp hM).2; omega
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hlt)
            (matchingWeight_nonneg _ _ hw M)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg
          (fun M => mul_nonneg (by positivity) (matchingWeight_nonneg _ _ hw M))
  linarith

end INTERP
end DetPermanentApprox.Main

-- ===== part: anal =====

open Filter Topology

namespace DetPermanentApprox.Main
namespace INTERP

noncomputable def hb (t : ℝ) : ℝ := Real.negMulLog t + Real.negMulLog (1 - t)

theorem H_gap {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s < 1) :
    -Real.log (1 - t) * (1 / t - 1 / s) ≤ hb t / t - hb s / s := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hts
  have h1t : 0 < 1 - t := by linarith
  have h1s : 0 < 1 - s := by linarith
  have key : hb t / t - hb s / s + Real.log (1 - t) * (1 / t - 1 / s) =
      Real.log (s / t) + ((1 - s) / s) * (Real.log (1 - s) - Real.log (1 - t)) := by
    unfold hb Real.negMulLog
    rw [Real.log_div hs0.ne' ht.ne']
    field_simp
    ring
  have hA : 1 - t / s ≤ Real.log (s / t) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hs0 ht)
    rwa [inv_div] at this
  have hB : Real.log (1 - t) - Real.log (1 - s) ≤ (s - t) / (1 - s) := by
    rw [← Real.log_div h1t.ne' h1s.ne']
    have := Real.log_le_sub_one_of_pos (div_pos h1t h1s)
    have e : (1 - t) / (1 - s) - 1 = (s - t) / (1 - s) := by field_simp; ring
    linarith
  have hC : ((1 - s) / s) * (Real.log (1 - s) - Real.log (1 - t)) ≥ -((s - t) / s) := by
    have hpos : 0 ≤ (1 - s) / s := div_nonneg h1s.le hs0.le
    have := mul_le_mul_of_nonneg_left hB hpos
    have e : (1 - s) / s * ((s - t) / (1 - s)) = (s - t) / s := by field_simp
    nlinarith
  have hD : 1 - t / s = (s - t) / s := by field_simp
  linarith

/-- Partition/telescoping lemma: a function whose decrements are quadratically small is monotone. -/
theorem le_of_quadratic (ψ : ℝ → ℝ) {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ψ x - ψ y ≤ K * (y - x) ^ 2) : ψ a ≤ ψ b := by
  have step : ∀ N : ℕ, 0 < N → ψ a - ψ b ≤ K * (b - a) ^ 2 / N := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    let x : ℕ → ℝ := fun k => a + k * ((b - a) / N)
    have hx0 : x 0 = a := by simp [x]
    have hxN : x N = b := by simp only [x]; field_simp; ring
    have hd : 0 ≤ (b - a) / N := div_nonneg (by linarith) hNr.le
    have tel : ψ (x 0) - ψ (x N) = ∑ k ∈ Finset.range N, (ψ (x k) - ψ (x (k + 1))) := by
      rw [Finset.sum_range_sub' (fun k => ψ (x k))]
    have each : ∀ k ∈ Finset.range N, ψ (x k) - ψ (x (k + 1)) ≤ K * ((b - a) / N) ^ 2 := by
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ N := by
        have := Finset.mem_range.mp hk; exact_mod_cast this
      have e : x (k + 1) - x k = (b - a) / N := by simp only [x]; push_cast; ring
      have hxk : a ≤ x k := by simp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hxk1 : x (k + 1) ≤ b := by
        simp only [x]; push_cast
        have : ((k : ℝ) + 1) * ((b - a) / N) ≤ N * ((b - a) / N) :=
          mul_le_mul_of_nonneg_right hk' hd
        have e2 : (N : ℝ) * ((b - a) / N) = b - a := by field_simp
        linarith
      have := h (x k) (x (k + 1)) hxk (by linarith) hxk1
      rwa [e] at this
    have hs := Finset.sum_le_sum each
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    rw [hx0, hxN] at tel
    have e3 : (N : ℝ) * (K * ((b - a) / N) ^ 2) = K * (b - a) ^ 2 / N := by
      field_simp
    linarith
  by_contra hlt
  push Not at hlt
  have hd : 0 < ψ a - ψ b := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (K * (b - a) ^ 2 / (ψ a - ψ b))
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by positivity) hd.le) hN
    exact_mod_cast this
  have := step N hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [div_lt_iff₀ hd] at hN
  rw [le_div_iff₀ hNr] at this
  nlinarith

end INTERP
end DetPermanentApprox.Main

namespace DetPermanentApprox.Main
namespace INTERP

theorem hb_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ hb t :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

theorem upper_of_steps (f : ℝ → ℝ) (c P : ℝ) (hc : 0 ≤ c)
    (h1 : ∀ t s, 0 < t → t < s → s < 1 →
      f t / t - f s / s ≤ -c * (1 / t - 1 / s) * Real.log (1 - s))
    (h2 : ∀ δ > 0, ∀ᶠ b in 𝓝[<] (1 : ℝ), f b ≤ P + δ)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : f t ≤ t * P + c * hb t := by
  let ψ : ℝ → ℝ := fun u => f u / u - c * (hb u / u)
  have mono : ∀ b, t < b → b < 1 → ψ t ≤ ψ b := by
    intro b htb hb1
    refine le_of_quadratic ψ htb.le (K := c / (t ^ 2 * (1 - b)))
      (div_nonneg hc (mul_nonneg (sq_nonneg t) (by linarith))) ?_
    intro x y hx hxy hy
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    have hx0 : 0 < x := lt_of_lt_of_le ht hx
    have hy0 : 0 < y := by linarith
    have hy1 : y < 1 := by linarith
    have hg := H_gap hx0 hxy.le hy1
    have hf := h1 x y hx0 hxy hy1
    have e1 : 1 / x - 1 / y = (y - x) / (x * y) := by field_simp
    have hA0 : 0 ≤ 1 / x - 1 / y := by rw [e1]; exact div_nonneg (by linarith) (by positivity)
    have hA : 1 / x - 1 / y ≤ (y - x) / t ^ 2 := by
      rw [e1]
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hB0 : 0 ≤ Real.log (1 - x) - Real.log (1 - y) := by
      have := Real.log_le_log (by linarith : (0:ℝ) < 1 - y) (by linarith : 1 - y ≤ 1 - x)
      linarith
    have hB : Real.log (1 - x) - Real.log (1 - y) ≤ (y - x) / (1 - b) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < 1 - x)
        (by linarith : (0:ℝ) < 1 - y))
      have hy1' : (1:ℝ) - y ≠ 0 := by linarith
      have e : (1 - x) / (1 - y) - 1 = (y - x) / (1 - y) := by field_simp; ring
      have : (y - x) / (1 - y) ≤ (y - x) / (1 - b) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      linarith
    have hprod : (1 / x - 1 / y) * (Real.log (1 - x) - Real.log (1 - y)) ≤
        (y - x) / t ^ 2 * ((y - x) / (1 - b)) :=
      mul_le_mul hA hB hB0 (by have : 0 ≤ y - x := by linarith
                               positivity)
    have hψ : ψ x - ψ y ≤ c * ((1 / x - 1 / y) * (Real.log (1 - x) - Real.log (1 - y))) := by
      simp only [ψ]
      nlinarith [mul_le_mul_of_nonneg_left hg hc]
    have e2 : (y - x) / t ^ 2 * ((y - x) / (1 - b)) = (y - x) ^ 2 / (t ^ 2 * (1 - b)) := by
      field_simp
    calc ψ x - ψ y ≤ c * ((y - x) ^ 2 / (t ^ 2 * (1 - b))) := by
          rw [← e2]; exact hψ.trans (mul_le_mul_of_nonneg_left hprod hc)
      _ = c / (t ^ 2 * (1 - b)) * (y - x) ^ 2 := by ring
  have key : ∀ δ > 0, ψ t ≤ P + δ := by
    intro δ hδ
    have ev1 := h2 (δ / 2) (by linarith)
    have ev2 : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Set.Ioo t 1 := Ioo_mem_nhdsLT ht1
    have hcont : Tendsto (fun b : ℝ => (P + δ / 2) / b) (𝓝[<] (1 : ℝ)) (𝓝 ((P + δ / 2) / 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.div tendsto_id one_ne_zero)
    have ev3 : ∀ᶠ b in 𝓝[<] (1 : ℝ), (P + δ / 2) / b < P + δ :=
      hcont.eventually (gt_mem_nhds (by rw [div_one]; linarith))
    obtain ⟨b, hb1, hb2, hb3⟩ := (ev1.and (ev2.and ev3)).exists
    have hb0 : 0 < b := lt_trans ht hb2.1
    have hψb : ψ b ≤ f b / b := by
      simp only [ψ]
      have := div_nonneg (hb_nonneg hb0.le hb2.2.le) hb0.le
      nlinarith [mul_nonneg hc this]
    have : f b / b ≤ (P + δ / 2) / b := div_le_div_of_nonneg_right hb1 hb0.le
    linarith [mono b hb2.1 hb2.2]
  have hψt : ψ t ≤ P := by
    by_contra hlt; push Not at hlt
    have := key ((ψ t - P) / 2) (by linarith); linarith
  simp only [ψ] at hψt
  have e : f t = t * (f t / t - c * (hb t / t)) + c * hb t := by field_simp; ring
  rw [e]
  nlinarith

end INTERP
end DetPermanentApprox.Main

-- ===== part: prune =====

open scoped BigOperators

set_option linter.unusedSectionVars false
namespace DetPermanentApprox.Main
namespace INTERP

section transfer
variable {V E E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E']
variable (G : Graph V E) (G' : Graph V E') (φ : E' ↪ E) (hends : ∀ e, G.ends (φ e) = G'.ends e)

def emb (M : Matching G') : Matching G :=
  ⟨M.val.map φ, by
    intro e he f hf hef v hv
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf
    rw [hends] at hv ⊢
    exact M.2 e' he' f' hf' (fun h => hef (by rw [h])) v hv⟩

theorem emb_injective : Function.Injective (emb G G' φ hends) := by
  intro M N h
  apply Subtype.ext
  have := congrArg Subtype.val h
  exact Finset.map_injective φ this

theorem covered_emb (M : Matching G') (v : V) :
    covered G (emb G G' φ hends M) v = covered G' M v := by
  unfold covered Incident emb
  congr 1
  apply propext
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    exact ⟨e', he', by rwa [hends] at hv⟩
  · rintro ⟨e', he', hv⟩
    exact ⟨φ e', Finset.mem_map_of_mem φ he', by rwa [hends]⟩

theorem weight_emb (w : E → ℝ) (w' : E' → ℝ) (hw : ∀ e, w (φ e) = w' e) (M : Matching G') :
    matchingWeight G w (emb G G' φ hends M) = matchingWeight G' w' M := by
  unfold matchingWeight emb
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun e _ => hw e)

/-- A law on `G` vanishing off the image of `emb` restricts to a law on `G'` with the same free energy. -/
theorem restrict_law (w : E → ℝ) (w' : E' → ℝ) (hw : ∀ e, w (φ e) = w' e) (t : ℝ)
    (ν : Matching G → ℝ) (hν : ν ∈ matchingLaws G t)
    (hsupp : ∀ M, M ∉ Set.range (emb G G' φ hends) → ν M = 0) :
    (ν ∘ emb G G' φ hends) ∈ matchingLaws G' t ∧
      freeEnergy G' w' (ν ∘ emb G G' φ hends) = freeEnergy G w ν := by
  have hinj := emb_injective G G' φ hends
  refine ⟨⟨⟨fun M => hν.1.1 _, ?_⟩, fun v => ?_⟩, ?_⟩
  · rw [← hν.1.2]
    exact Fintype.sum_of_injective _ hinj _ _ (fun M hM => hsupp M hM) (fun M => rfl)
  · rw [← hν.2 v]
    exact Fintype.sum_of_injective _ hinj _ _ (fun M hM => by rw [hsupp M hM, zero_mul])
      (fun M => by simp [covered_emb])
  · unfold freeEnergy OAI.MatchingEntropy.entropy
    congr 1
    · exact Fintype.sum_of_injective _ hinj _ _ (fun M hM => by rw [hsupp M hM]; simp)
        (fun M => rfl)
    · exact Fintype.sum_of_injective _ hinj _ _ (fun M hM => by rw [hsupp M hM, zero_mul])
        (fun M => by simp [weight_emb G G' φ hends w w' hw])

include hends in
/-- A law on `G'` extends by zero to a law on `G` with the same free energy. -/
theorem extend_law (w : E → ℝ) (w' : E' → ℝ) (hw : ∀ e, w (φ e) = w' e) (t : ℝ)
    (ν' : Matching G' → ℝ) (hν : ν' ∈ matchingLaws G' t) :
    ∃ ν ∈ matchingLaws G t, freeEnergy G w ν = freeEnergy G' w' ν' := by
  classical
  have hinj := emb_injective G G' φ hends
  let ν : Matching G → ℝ := fun M => ∑ M', if emb G G' φ hends M' = M then ν' M' else 0
  have hνe : ∀ M', ν (emb G G' φ hends M') = ν' M' := by
    intro M'
    simp only [ν]
    rw [Finset.sum_eq_single M']
    · simp
    · intro N _ hN; rw [if_neg (fun h => hN (hinj h))]
    · simp
  have hν0 : ∀ M, M ∉ Set.range (emb G G' φ hends) → ν M = 0 := by
    intro M hM
    apply Finset.sum_eq_zero
    intro M' _
    rw [if_neg (fun h => hM ⟨M', h⟩)]
  have hcomp : ν ∘ emb G G' φ hends = ν' := funext hνe
  have hlaw : ν ∈ matchingLaws G t := by
    refine ⟨⟨fun M => Finset.sum_nonneg (fun M' _ => ?_), ?_⟩, fun v => ?_⟩
    · split_ifs
      · exact hν.1.1 M'
      · exact le_refl 0
    · rw [← hν.1.2]
      exact (Fintype.sum_of_injective _ hinj _ _ (fun M hM => hν0 M hM) (fun M => (hνe M).symm)).symm
    · rw [← hν.2 v]
      exact (Fintype.sum_of_injective _ hinj _ _ (fun M hM => by rw [hν0 M hM, zero_mul])
        (fun M => by rw [hνe, covered_emb])).symm
  refine ⟨ν, hlaw, ?_⟩
  have := (restrict_law G G' φ hends w w' hw t ν hlaw hν0).2
  rw [hcomp] at this
  exact this.symm

end transfer

end INTERP
end DetPermanentApprox.Main

namespace DetPermanentApprox.Main
namespace INTERP

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

def InPM (i j : Fin n) : Prop := ∃ σ : Equiv.Perm (Fin n), σ i = j ∧ ∀ k, 0 < A k (σ k)

open Classical in
noncomputable def prune : Matrix (Fin n) (Fin n) ℝ := fun i j => if InPM A i j then A i j else 0

theorem prune_nonneg (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : 0 ≤ prune A i j := by
  unfold prune; split_ifs <;> simp [hA]

theorem prune_pos {i j : Fin n} (h : 0 < prune A i j) : InPM A i j ∧ prune A i j = A i j := by
  unfold prune at *; split_ifs at * with hh
  · exact ⟨hh, rfl⟩
  · simp at h

theorem prune_of_InPM {i j : Fin n} (h : InPM A i j) : prune A i j = A i j := by
  unfold prune; rw [if_pos h]

theorem totalSupport_prune : TotalSupport (prune A) := by
  intro i j hij
  obtain ⟨⟨σ, hσ, hpos⟩, _⟩ := prune_pos A hij
  refine ⟨σ, hσ, fun k => ?_⟩
  rw [prune_of_InPM A ⟨σ, rfl, hpos⟩]; exact hpos k

theorem permanent_prune (hA : ∀ i j, 0 ≤ A i j) : (prune A).permanent = A.permanent := by
  unfold Matrix.permanent
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hall : ∀ i, 0 < A (σ i) i
  · refine Finset.prod_congr rfl (fun i _ => prune_of_InPM A ⟨σ⁻¹, by simp, fun k => ?_⟩)
    have := hall (σ⁻¹ k); simpa using this
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have h0 : A (σ i) i = 0 := le_antisymm hi (hA _ _)
    rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ i) h0]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold prune; split_ifs <;> simp [h0]

/-- edge embedding of the pruned support graph into the support graph -/
def pruneEmb : Support (prune A) ↪ Support A where
  toFun e := ⟨e.val, by
    have := prune_pos A e.2; rw [← this.2]; exact e.2⟩
  inj' e f h := Subtype.ext (by simpa using congrArg Subtype.val h)

theorem pruneEmb_ends (e : Support (prune A)) :
    (supportGraph A).ends (pruneEmb A e) = (supportGraph (prune A)).ends e := rfl

theorem pruneEmb_weight (e : Support (prune A)) :
    supportWeights A (pruneEmb A e) = supportWeights (prune A) e := by
  unfold supportWeights; exact (prune_pos A e.2).2.symm

/-- Birkhoff step: a law with uniform vertex marginals `t > 0` only charges matchings whose edges
lie in perfect matchings of the support. -/
theorem law_support (hA : ∀ i j, 0 ≤ A i j) (t : ℝ) (ht : 0 < t)
    (ν : Matching (supportGraph A) → ℝ) (hν : ν ∈ matchingLaws (supportGraph A) t)
    (M : Matching (supportGraph A)) (hM : ν M ≠ 0) (e : Support A) (he : e ∈ M.val) :
    InPM A e.val.1 e.val.2 := by
  classical
  let ind : Matching (supportGraph A) → Fin n → Fin n → ℝ :=
    fun M i j => if ∃ f ∈ M.val, f.val = (i, j) then 1 else 0
  let x : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ M, ν M * ind M i j
  have hνnn := hν.1.1
  have hind_nn : ∀ M i j, 0 ≤ ind M i j := fun M i j => by simp only [ind]; split_ifs <;> norm_num
  have hrow : ∀ M i, ∑ j, ind M i j = covered (supportGraph A) M (Sum.inl i) := by
    intro M i
    unfold covered
    by_cases h : ∃ f ∈ M.val, f.val.1 = i
    · obtain ⟨f, hf, hfi⟩ := h
      rw [if_pos ⟨f, hf, (incident_inl A i f).2 hfi⟩]
      rw [Finset.sum_eq_single f.val.2]
      · simp only [ind]; rw [if_pos ⟨f, hf, by rw [← hfi]⟩]
      · intro j _ hj
        simp only [ind]; rw [if_neg]
        rintro ⟨g, hg, hgv⟩
        have : g = f := row_inj A M hg hf (by rw [hgv, hfi])
        apply hj; rw [← this, hgv]
      · simp
    · rw [if_neg (fun ⟨f, hf, hfi⟩ => h ⟨f, hf, (incident_inl A i f).1 hfi⟩)]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp only [ind]; rw [if_neg]
      rintro ⟨g, hg, hgv⟩; exact h ⟨g, hg, by rw [hgv]⟩
  have hcol : ∀ M j, ∑ i, ind M i j = covered (supportGraph A) M (Sum.inr j) := by
    intro M j
    unfold covered
    by_cases h : ∃ f ∈ M.val, f.val.2 = j
    · obtain ⟨f, hf, hfj⟩ := h
      rw [if_pos ⟨f, hf, (incident_inr A j f).2 hfj⟩]
      rw [Finset.sum_eq_single f.val.1]
      · simp only [ind]; rw [if_pos ⟨f, hf, by rw [← hfj]⟩]
      · intro i _ hi
        simp only [ind]; rw [if_neg]
        rintro ⟨g, hg, hgv⟩
        have : g = f := col_inj A M hg hf (by rw [hgv, hfj])
        apply hi; rw [← this, hgv]
      · simp
    · rw [if_neg (fun ⟨f, hf, hfj⟩ => h ⟨f, hf, (incident_inr A j f).1 hfj⟩)]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp only [ind]; rw [if_neg]
      rintro ⟨g, hg, hgv⟩; exact h ⟨g, hg, by rw [hgv]⟩
  have hxrow : ∀ i, ∑ j, x i j = t := by
    intro i; simp only [x]; rw [Finset.sum_comm]
    rw [← hν.2 (Sum.inl i)]
    refine Finset.sum_congr rfl (fun M _ => ?_)
    rw [← Finset.mul_sum, hrow]
  have hxcol : ∀ j, ∑ i, x i j = t := by
    intro j; simp only [x]; rw [Finset.sum_comm]
    rw [← hν.2 (Sum.inr j)]
    refine Finset.sum_congr rfl (fun M _ => ?_)
    rw [← Finset.mul_sum, hcol]
  let X : Matrix (Fin n) (Fin n) ℝ := fun i j => x i j / t
  have hX : X ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => div_nonneg (Finset.sum_nonneg (fun M _ =>
      mul_nonneg (hνnn M) (hind_nn M i j))) ht.le, fun i => ?_, fun j => ?_⟩
    · simp only [X]; rw [← Finset.sum_div, hxrow, div_self ht.ne']
    · simp only [X]; rw [← Finset.sum_div, hxcol, div_self ht.ne']
  obtain ⟨wt, hw0, -, hwX⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hX
  have hXentry : ∀ i j, X i j = ∑ σ : Equiv.Perm (Fin n), wt σ * (if σ i = j then 1 else 0) := by
    intro i j
    rw [← hwX]
    simp [Matrix.sum_apply, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]
  have hxpos : ∀ M' : Matching (supportGraph A), ν M' ≠ 0 → ∀ f ∈ M'.val,
      0 < X f.val.1 f.val.2 := by
    intro M' hM' f hf
    apply div_pos _ ht
    have : ν M' * ind M' f.val.1 f.val.2 ≤ x f.val.1 f.val.2 :=
      Finset.single_le_sum (f := fun M => ν M * ind M f.val.1 f.val.2)
        (fun M _ => mul_nonneg (hνnn M) (hind_nn M _ _)) (Finset.mem_univ M')
    have hi : ind M' f.val.1 f.val.2 = 1 := by simp only [ind]; rw [if_pos ⟨f, hf, rfl⟩]
    rw [hi, mul_one] at this
    exact lt_of_lt_of_le (lt_of_le_of_ne (hνnn M') (Ne.symm hM')) this
  have hpos := hxpos M hM e he
  rw [hXentry] at hpos
  have hex : ∃ σ : Equiv.Perm (Fin n), 0 < wt σ * (if σ e.val.1 = e.val.2 then 1 else 0) := by
    by_contra hcon; push Not at hcon
    have := Finset.sum_nonpos (fun σ (_ : σ ∈ Finset.univ) => hcon σ); linarith
  obtain ⟨σ, hσ⟩ := hex
  have hσe : σ e.val.1 = e.val.2 := by
    by_contra hne; rw [if_neg hne, mul_zero] at hσ; exact lt_irrefl _ hσ
  rw [if_pos hσe, mul_one] at hσ
  refine ⟨σ, hσe, fun k => ?_⟩
  have hXk : 0 < X k (σ k) := by
    rw [hXentry]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun τ : Equiv.Perm (Fin n) => wt τ * (if τ k = σ k then 1 else 0))
      (fun τ _ => mul_nonneg (hw0 τ) (by split_ifs <;> norm_num)) (Finset.mem_univ σ))
    simp [hσ]
  have hxk : 0 < x k (σ k) := by
    have := hXk; simp only [X] at this
    exact (div_pos_iff_of_pos_right ht).mp this
  have hex2 : ∃ M', 0 < ν M' * ind M' k (σ k) := by
    by_contra hcon; push Not at hcon
    have := Finset.sum_nonpos (fun M' (_ : M' ∈ Finset.univ) => hcon M'); simp only [x] at hxk; linarith
  obtain ⟨M', hM'⟩ := hex2
  have hind : ind M' k (σ k) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hM'; exact lt_irrefl _ hM'
  simp only [ind] at hind
  split_ifs at hind with hf
  · obtain ⟨f, -, hfv⟩ := hf
    have := f.2; rw [hfv] at this; exact this
  · exact absurd rfl hind

end INTERP
end DetPermanentApprox.Main

namespace DetPermanentApprox.Main
namespace INTERP

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

theorem restrict_prune (hA : ∀ i j, 0 ≤ A i j) (t : ℝ) (ht : 0 < t)
    (ν : Matching (supportGraph A) → ℝ) (hν : ν ∈ matchingLaws (supportGraph A) t) :
    ∃ ν' ∈ matchingLaws (supportGraph (prune A)) t,
      freeEnergy (supportGraph (prune A)) (supportWeights (prune A)) ν' =
        freeEnergy (supportGraph A) (supportWeights A) ν := by
  classical
  have hsupp : ∀ M, M ∉ Set.range (emb (supportGraph A) (supportGraph (prune A)) (pruneEmb A)
      (pruneEmb_ends A)) → ν M = 0 := by
    intro M hM
    by_contra hne
    apply hM
    have hin : ∀ e ∈ M.val, InPM A e.val.1 e.val.2 := law_support A hA t ht ν hν M hne
    let M' : Matching (supportGraph (prune A)) :=
      ⟨Finset.univ.filter (fun e' => pruneEmb A e' ∈ M.val), by
        intro e he f hf hef v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hf
        have := M.2 _ he _ hf (fun h => hef ((pruneEmb A).injective h)) v (by rwa [pruneEmb_ends])
        rwa [pruneEmb_ends] at this⟩
    refine ⟨M', Subtype.ext ?_⟩
    ext e
    simp only [emb, M', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e', he', rfl⟩; exact he'
    · intro he
      have hpos : 0 < prune A e.val.1 e.val.2 := by
        rw [prune_of_InPM A (hin e he)]; exact e.2
      exact ⟨⟨e.val, hpos⟩, he, rfl⟩
  obtain ⟨h1, h2⟩ := restrict_law (supportGraph A) (supportGraph (prune A)) (pruneEmb A)
    (pruneEmb_ends A) (supportWeights A) (supportWeights (prune A)) (pruneEmb_weight A) t ν hν hsupp
  exact ⟨_, h1, h2⟩

theorem extend_prune (t : ℝ) (ν' : Matching (supportGraph (prune A)) → ℝ)
    (hν : ν' ∈ matchingLaws (supportGraph (prune A)) t) :
    ∃ ν ∈ matchingLaws (supportGraph A) t,
      freeEnergy (supportGraph A) (supportWeights A) ν =
        freeEnergy (supportGraph (prune A)) (supportWeights (prune A)) ν' :=
  extend_law (supportGraph A) (supportGraph (prune A)) (pruneEmb A) (pruneEmb_ends A)
    (supportWeights A) (supportWeights (prune A)) (pruneEmb_weight A) t ν' hν

end INTERP
end DetPermanentApprox.Main

-- ===== part: shearer =====

open scoped BigOperators

namespace DetPermanentApprox.Main
namespace INTERP

section bern
set_option linter.unusedSectionVars false
variable {ι : Type} [DecidableEq ι]

noncomputable def bw (t : ℝ) (s S : Finset ι) : ℝ := t ^ S.card * (1 - t) ^ (s.card - S.card)

theorem bw_sum_one (t : ℝ) (s : Finset ι) : ∑ S ∈ s.powerset, bw t s S = 1 := by
  unfold bw
  rw [Finset.sum_pow_mul_eq_add_pow]; simp

theorem bw_insert (t : ℝ) {a : ι} {s0 : Finset ι} (ha : a ∉ s0) (S : Finset ι) (hS : S ⊆ s0) :
    bw t (insert a s0) S = (1 - t) * bw t s0 S ∧
      bw t (insert a s0) (insert a S) = t * bw t s0 S := by
  have haS : a ∉ S := fun h => ha (hS h)
  have hc := Finset.card_le_card hS
  unfold bw
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS]
  constructor
  · rw [show s0.card + 1 - S.card = (s0.card - S.card) + 1 by omega, pow_succ]; ring
  · rw [show s0.card + 1 - (S.card + 1) = s0.card - S.card by omega, pow_succ]; ring

/-- Shearer-type inequality for submodular set functions under independent `t`-thinning. -/
theorem shearer_setfun (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ (s : Finset ι) (f : Finset ι → ℝ), f ∅ = 0 →
      (∀ X Y, X ⊆ s → Y ⊆ s → f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y) →
      t * f s ≤ ∑ S ∈ s.powerset, bw t s S * f S := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro f hf0 _; simp [hf0, bw]
  | insert a s0 ha ih =>
    intro f hf0 hsub
    rw [Finset.sum_powerset_insert ha]
    have e1 : ∑ S ∈ s0.powerset, bw t (insert a s0) S * f S =
        (1 - t) * ∑ S ∈ s0.powerset, bw t s0 S * f S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [(bw_insert t ha S (Finset.mem_powerset.mp hS)).1]; ring
    have e2 : ∑ S ∈ s0.powerset, bw t (insert a s0) (insert a S) * f (insert a S) =
        t * ∑ S ∈ s0.powerset, bw t s0 S * (f (insert a S) - f {a}) + t * f {a} := by
      have hsum := bw_sum_one t s0
      have hc : t * f {a} = ∑ S ∈ s0.powerset, t * (bw t s0 S * f {a}) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
      rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [(bw_insert t ha S (Finset.mem_powerset.mp hS)).2]; ring
    rw [e1, e2]
    have h1 := ih f hf0 (fun X Y hX hY => hsub X Y (hX.trans (Finset.subset_insert _ _))
      (hY.trans (Finset.subset_insert _ _)))
    have h2 := ih (fun S => f (insert a S) - f {a}) (by simp)
      (fun X Y hX hY => by
        have := hsub (insert a X) (insert a Y) (Finset.insert_subset_insert _ hX)
          (Finset.insert_subset_insert _ hY)
        rw [← Finset.insert_union_distrib, ← Finset.insert_inter_distrib] at this
        linarith)
    have h3 := hsub s0 {a} (Finset.subset_insert _ _) (by simp)
    have hu : s0 ∪ {a} = insert a s0 := by rw [Finset.union_comm]; rfl
    have hi : s0 ∩ {a} = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro hx rfl; exact ha hx
    rw [hu, hi, hf0] at h3
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - t),
      mul_le_mul_of_nonneg_left h2 ht0, mul_nonneg ht0 (by linarith : (0:ℝ) ≤ 1 - t)]

theorem bw_mem (t : ℝ) {s : Finset ι} {a : ι} (ha : a ∈ s) :
    ∑ S ∈ s.powerset, bw t s S * (if a ∈ S then 1 else 0) = t := by
  have hs : s = insert a (s.erase a) := (Finset.insert_erase ha).symm
  have hna : a ∉ s.erase a := Finset.notMem_erase a s
  rw [hs, Finset.sum_powerset_insert hna]
  have e1 : ∑ S ∈ (s.erase a).powerset, bw t (insert a (s.erase a)) S * (if a ∈ S then 1 else 0)
      = 0 := Finset.sum_eq_zero (fun S hS => by
        rw [if_neg (fun h => hna (Finset.mem_powerset.mp hS h))]; ring)
  rw [e1, zero_add]
  calc _ = ∑ S ∈ (s.erase a).powerset, t * bw t (s.erase a) S :=
        Finset.sum_congr rfl (fun S hS => by
          rw [if_pos (Finset.mem_insert_self _ _), (bw_insert t hna S (Finset.mem_powerset.mp hS)).2]
          ring)
    _ = t := by rw [← Finset.mul_sum, bw_sum_one, mul_one]

end bern

end INTERP
end DetPermanentApprox.Main

-- ===== part: ent =====

open scoped BigOperators

namespace DetPermanentApprox.Main
namespace INTERP

section ent
set_option linter.unusedSectionVars false
variable {Ω ι β : Type} [Fintype Ω] (c : Ω → ι → β)

/-- `ω` and `ω'` agree on the coordinates in `S`. -/
def agree (S : Finset ι) (ω ω' : Ω) : Prop := ∀ j ∈ S, c ω j = c ω' j

theorem agree_refl (S : Finset ι) (ω : Ω) : agree c S ω ω := fun _ _ => rfl
theorem agree_symm {S : Finset ι} {ω ω' : Ω} (h : agree c S ω ω') : agree c S ω' ω :=
  fun j hj => (h j hj).symm
theorem agree_trans {S : Finset ι} {a b d : Ω} (h1 : agree c S a b) (h2 : agree c S b d) :
    agree c S a d := fun j hj => (h1 j hj).trans (h2 j hj)
theorem agree_mono {S T : Finset ι} (hST : S ⊆ T) {a b : Ω} (h : agree c T a b) : agree c S a b :=
  fun j hj => h j (hST hj)

open Classical in
noncomputable def mass (π : Ω → ℝ) (S : Finset ι) (ω : Ω) : ℝ :=
  ∑ ω', if agree c S ω' ω then π ω' else 0

noncomputable def Kf (π : Ω → ℝ) (S : Finset ι) : ℝ :=
  ∑ ω, π ω * Real.log (mass c π S ω)

variable {c}

theorem mass_congr (π : Ω → ℝ) {S : Finset ι} {ω ω' : Ω} (h : agree c S ω ω') :
    mass c π S ω = mass c π S ω' := by
  unfold mass
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : agree c S a ω
  · rw [if_pos ha, if_pos (agree_trans c ha h)]
  · rw [if_neg ha, if_neg (fun h' => ha (agree_trans c h' (agree_symm c h)))]

theorem le_mass (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (S : Finset ι) (ω : Ω) :
    π ω ≤ mass c π S ω := by
  classical
  unfold mass
  have := Finset.single_le_sum (f := fun ω' => if agree c S ω' ω then π ω' else 0)
    (fun a _ => by split_ifs <;> simp [hπ]) (Finset.mem_univ ω)
  simpa [agree_refl] using this

theorem mass_nonneg (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (S : Finset ι) (ω : Ω) :
    0 ≤ mass c π S ω :=
  (hπ ω).trans (le_mass (c := c) π hπ S ω)

theorem mass_empty (π : Ω → ℝ) (ω : Ω) : mass c π ∅ ω = ∑ a, π a := by
  unfold mass; simp [agree]

theorem Kf_empty (π : Ω → ℝ) (h1 : ∑ a, π a = 1) : Kf c π ∅ = 0 := by
  unfold Kf; simp [mass_empty, h1]

theorem mass_univ [Fintype ι] (hc : Function.Injective c) (π : Ω → ℝ) (ω : Ω) :
    mass c π Finset.univ ω = π ω := by
  classical
  unfold mass
  rw [Finset.sum_eq_single ω]
  · rw [if_pos (agree_refl c _ _)]
  · intro b _ hb; rw [if_neg]; intro h; exact hb (hc (funext fun j => h j (Finset.mem_univ j)))
  · simp

open Classical in
/-- The key fiber estimate. -/
theorem inner_bound [DecidableEq ι] (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (X Y : Finset ι) (a b : Ω) :
    ∑ ω, π ω * ((if agree c X a ω then π a else 0) * (if agree c Y b ω then π b else 0)) /
        (mass c π (X ∪ Y) ω * mass c π (X ∩ Y) ω) ≤
      (if agree c (X ∩ Y) b a then π a * π b / mass c π (X ∩ Y) a else 0) := by
  classical
  by_cases h : ∃ ω0, agree c X a ω0 ∧ agree c Y b ω0
  · obtain ⟨ω0, hX0, hY0⟩ := h
    have hI : agree c (X ∩ Y) b a := fun j hj =>
      (hY0 j (Finset.mem_of_mem_inter_right hj)).trans
        (hX0 j (Finset.mem_of_mem_inter_left hj)).symm
    rw [if_pos hI]
    have key : ∀ ω, π ω * ((if agree c X a ω then π a else 0) * (if agree c Y b ω then π b else 0)) /
        (mass c π (X ∪ Y) ω * mass c π (X ∩ Y) ω) =
        (if agree c (X ∪ Y) ω ω0 then π ω else 0) *
          (π a * π b / (mass c π (X ∪ Y) ω0 * mass c π (X ∩ Y) a)) := by
      intro ω
      by_cases hω : agree c (X ∪ Y) ω ω0
      · have hXω : agree c X a ω :=
          agree_trans c hX0 (agree_symm c (agree_mono c Finset.subset_union_left hω))
        have hYω : agree c Y b ω :=
          agree_trans c hY0 (agree_symm c (agree_mono c Finset.subset_union_right hω))
        rw [if_pos hXω, if_pos hYω, if_pos hω, mass_congr π hω,
          mass_congr π (agree_mono c Finset.inter_subset_left (agree_symm c hXω))]
        ring
      · rw [if_neg hω, zero_mul]
        have : ¬ (agree c X a ω ∧ agree c Y b ω) := by
          rintro ⟨h1, h2⟩
          apply hω
          intro j hj
          rcases Finset.mem_union.mp hj with hj | hj
          · exact (h1 j hj).symm.trans (hX0 j hj)
          · exact (h2 j hj).symm.trans (hY0 j hj)
        by_cases h1 : agree c X a ω
        · rw [if_neg (fun h2 => this ⟨h1, h2⟩)]; simp
        · rw [if_neg h1]; simp
    rw [Finset.sum_congr rfl (fun ω _ => key ω), ← Finset.sum_mul]
    change mass c π (X ∪ Y) ω0 * _ ≤ _
    set m := mass c π (X ∪ Y) ω0
    have hm : 0 ≤ m := mass_nonneg π hπ _ _
    have hq : 0 ≤ π a * π b / mass c π (X ∩ Y) a :=
      div_nonneg (mul_nonneg (hπ a) (hπ b)) (mass_nonneg π hπ _ _)
    rcases hm.eq_or_lt with h0 | hpos
    · rw [← h0]; simpa using hq
    · apply le_of_eq; field_simp
  · push Not at h
    have : ∀ ω, π ω * ((if agree c X a ω then π a else 0) * (if agree c Y b ω then π b else 0)) /
        (mass c π (X ∪ Y) ω * mass c π (X ∩ Y) ω) = 0 := by
      intro ω
      by_cases h1 : agree c X a ω
      · rw [if_neg (h ω h1)]; simp
      · rw [if_neg h1]; simp
    rw [Finset.sum_congr rfl (fun ω _ => this ω), Finset.sum_const_zero]
    split_ifs
    · exact div_nonneg (mul_nonneg (hπ a) (hπ b)) (mass_nonneg π hπ _ _)
    · exact le_refl _

open Classical in
/-- Submodularity of entropy, in the form `K X + K Y ≤ K (X ∪ Y) + K (X ∩ Y)` for
`K S = ∑ π log π_S`. -/
theorem Kf_supermod [DecidableEq ι] (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (h1 : ∑ a, π a = 1)
    (X Y : Finset ι) : Kf c π X + Kf c π Y ≤ Kf c π (X ∪ Y) + Kf c π (X ∩ Y) := by
  classical
  set mX := mass c π X
  set mY := mass c π Y
  set mU := mass c π (X ∪ Y)
  set mI := mass c π (X ∩ Y)
  -- pointwise log bound
  have hpt : ∀ ω, π ω * Real.log (mX ω) + π ω * Real.log (mY ω) - π ω * Real.log (mU ω) -
      π ω * Real.log (mI ω) ≤ π ω * (mX ω * mY ω / (mU ω * mI ω)) - π ω := by
    intro ω
    rcases (hπ ω).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    have hx := hp.trans_le (le_mass (c := c) π hπ X ω)
    have hy := hp.trans_le (le_mass (c := c) π hπ Y ω)
    have hu := hp.trans_le (le_mass (c := c) π hπ (X ∪ Y) ω)
    have hi := hp.trans_le (le_mass (c := c) π hπ (X ∩ Y) ω)
    have hq : 0 < mX ω * mY ω / (mU ω * mI ω) := by positivity
    have hl := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx.ne' hy.ne',
      Real.log_mul hu.ne' hi.ne'] at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hsum : ∑ ω, π ω * (mX ω * mY ω / (mU ω * mI ω)) ≤ 1 := by
    have e1 : ∀ ω, π ω * (mX ω * mY ω / (mU ω * mI ω)) =
        ∑ a, ∑ b, π ω * ((if agree c X a ω then π a else 0) * (if agree c Y b ω then π b else 0)) /
          (mU ω * mI ω) := by
      intro ω
      simp only [mX, mY, mass]
      rw [Finset.sum_mul_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_congr rfl (fun ω _ => e1 ω), Finset.sum_comm]
    calc ∑ a, ∑ ω, ∑ b, π ω * ((if agree c X a ω then π a else 0) *
            (if agree c Y b ω then π b else 0)) / (mU ω * mI ω)
        = ∑ a, ∑ b, ∑ ω, π ω * ((if agree c X a ω then π a else 0) *
            (if agree c Y b ω then π b else 0)) / (mU ω * mI ω) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ ≤ ∑ a, ∑ b, (if agree c (X ∩ Y) b a then π a * π b / mI a else 0) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => inner_bound π hπ X Y a b))
      _ ≤ ∑ a, π a := by
          apply Finset.sum_le_sum
          intro a _
          have : ∑ b, (if agree c (X ∩ Y) b a then π a * π b / mI a else 0) =
              π a / mI a * mI a := by
            simp only [mI, mass, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            split_ifs <;> ring
          rw [this]
          rcases (hπ a).eq_or_lt with h0 | hp
          · rw [← h0]; simp
          · rw [div_mul_cancel₀ _ (hp.trans_le (le_mass (c := c) π hπ _ a)).ne']
      _ = 1 := h1
  have := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  unfold Kf
  linarith

end ent

end INTERP
end DetPermanentApprox.Main

-- ===== part: lower =====

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace DetPermanentApprox.Main
namespace INTERP

section lower
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- Probability of `σ` under the permanent measure. -/
noncomputable def piw (σ : Equiv.Perm (Fin n)) : ℝ := (∏ j, A (σ j) j) / A.permanent

def PosPerm (σ : Equiv.Perm (Fin n)) : Prop := ∀ j, 0 < A (σ j) j

theorem permanent_eq : A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ j, A (σ j) j := rfl

theorem piw_nonneg (hA : ∀ i j, 0 ≤ A i j) (σ : Equiv.Perm (Fin n)) : 0 ≤ piw A σ := by
  unfold piw
  apply div_nonneg (Finset.prod_nonneg (fun j _ => hA _ _))
  rw [permanent_eq]; exact Finset.sum_nonneg (fun σ _ => Finset.prod_nonneg (fun j _ => hA _ _))

theorem piw_sum (hp : 0 < A.permanent) : ∑ σ, piw A σ = 1 := by
  unfold piw; rw [← Finset.sum_div, ← permanent_eq, div_self hp.ne']

theorem piw_pos (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (σ : Equiv.Perm (Fin n)) :
    0 < piw A σ ↔ PosPerm A σ := by
  constructor
  · intro h j
    rcases (hA (σ j) j).eq_or_lt with h0 | h0
    · exfalso
      have : ∏ k, A (σ k) k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
      unfold piw at h; rw [this, zero_div] at h; exact lt_irrefl _ h
    · exact h0
  · intro h
    exact div_pos (Finset.prod_pos (fun j _ => h j)) hp

theorem piw_zero (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (σ : Equiv.Perm (Fin n))
    (h : ¬ PosPerm A σ) : piw A σ = 0 := by
  rcases (piw_nonneg A hA σ).eq_or_lt with h0 | h0
  · exact h0.symm
  · exact absurd ((piw_pos A hA hp σ).1 h0) h

/-- The edges `(σ j, j)`, `j ∈ S`, that lie in the support of `A`. -/
noncomputable def edgesOf (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Finset (Support A) :=
  Finset.univ.filter (fun e => e.val.2 ∈ S ∧ σ e.val.2 = e.val.1)

theorem edgesOf_isMatching (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    EdmondsMatching65.Polyhedron.IsMatching (supportGraph A) (edgesOf A σ S) := by
  intro e he f hf hne v hve hvf
  simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at he hf
  apply hne
  have hve' : Incident (supportGraph A) v e := hve
  have hvf' : Incident (supportGraph A) v f := hvf
  rcases v with i | j
  · rw [incident_inl] at hve' hvf'
    have h2 : e.val.2 = f.val.2 := σ.injective (by rw [he.2, hf.2, hve', hvf'])
    exact Subtype.ext (Prod.ext (by rw [hve', hvf']) h2)
  · rw [incident_inr] at hve' hvf'
    have h2 : e.val.2 = f.val.2 := by rw [hve', hvf']
    exact Subtype.ext (Prod.ext (by rw [← he.2, ← hf.2, h2]) h2)

/-- The thinned matching. -/
noncomputable def Phi0 (ω : Equiv.Perm (Fin n) × Finset (Fin n)) : Matching (supportGraph A) :=
  ⟨edgesOf A ω.1 ω.2, edgesOf_isMatching A ω.1 ω.2⟩

/-- The source edge of column `j` under `σ`. -/
def edgeAt (σ : Equiv.Perm (Fin n)) (h : PosPerm A σ) (j : Fin n) : Support A := ⟨(σ j, j), h j⟩

theorem mem_edgesOf (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (e : Support A) :
    e ∈ edgesOf A σ S ↔ e.val.2 ∈ S ∧ σ e.val.2 = e.val.1 := by
  simp [edgesOf]

theorem Phi0_eq_iff (σ σ' : Equiv.Perm (Fin n)) (S S' : Finset (Fin n)) (h : PosPerm A σ)
    (h' : PosPerm A σ') :
    Phi0 A (σ', S') = Phi0 A (σ, S) ↔ S' = S ∧ agree (fun τ : Equiv.Perm (Fin n) => ⇑τ) S σ' σ := by
  constructor
  · intro heq
    have heq' : edgesOf A σ' S' = edgesOf A σ S := congrArg Subtype.val heq
    have sub : ∀ (τ τ' : Equiv.Perm (Fin n)) (T T' : Finset (Fin n)), PosPerm A τ →
        edgesOf A τ' T' = edgesOf A τ T → ∀ j ∈ T, j ∈ T' ∧ τ' j = τ j := by
      intro τ τ' T T' hτ he j hj
      have : edgeAt A τ hτ j ∈ edgesOf A τ T := by
        rw [mem_edgesOf]; exact ⟨hj, rfl⟩
      rw [← he, mem_edgesOf] at this
      exact this
    refine ⟨?_, fun j hj => (sub σ σ' S S' h heq' j hj).2⟩
    ext j
    exact ⟨fun hj => (sub σ' σ S' S h' heq'.symm j hj).1, fun hj => (sub σ σ' S S' h heq' j hj).1⟩
  · rintro ⟨rfl, hag⟩
    apply Subtype.ext
    change edgesOf A σ' S' = edgesOf A σ S'
    ext e
    rw [mem_edgesOf, mem_edgesOf]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hag _ h1).symm.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hag _ h1).trans h2⟩

theorem weight_Phi0 (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (h : PosPerm A σ) :
    matchingWeight (supportGraph A) (supportWeights A) (Phi0 A (σ, S)) = ∏ j ∈ S, A (σ j) j := by
  unfold matchingWeight Phi0
  apply Finset.prod_nbij (fun e : Support A => e.val.2)
  · intro e he; exact ((mem_edgesOf A σ S e).1 he).1
  · intro e he f hf hef
    have he' := (mem_edgesOf A σ S e).1 he
    have hf' := (mem_edgesOf A σ S f).1 hf
    exact Subtype.ext (Prod.ext (by rw [← he'.2, ← hf'.2]; exact congrArg σ hef) hef)
  · intro j hj
    exact ⟨edgeAt A σ h j, (mem_edgesOf A σ S _).2 ⟨hj, rfl⟩, rfl⟩
  · intro e he
    have he' := (mem_edgesOf A σ S e).1 he
    simp only [supportWeights]; rw [he'.2]

theorem covered_Phi0_inr (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (h : PosPerm A σ)
    (j : Fin n) : covered (supportGraph A) (Phi0 A (σ, S)) (Sum.inr j) = if j ∈ S then 1 else 0 := by
  classical
  unfold covered
  congr 1
  apply propext
  constructor
  · rintro ⟨e, he, hi⟩
    rw [incident_inr] at hi
    have := ((mem_edgesOf A σ S e).1 he).1; rwa [hi] at this
  · intro hj
    exact ⟨edgeAt A σ h j, (mem_edgesOf A σ S _).2 ⟨hj, rfl⟩, (incident_inr A j _).2 rfl⟩

theorem covered_Phi0_inl (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (h : PosPerm A σ)
    (i : Fin n) :
    covered (supportGraph A) (Phi0 A (σ, S)) (Sum.inl i) = if σ.symm i ∈ S then 1 else 0 := by
  classical
  unfold covered
  congr 1
  apply propext
  constructor
  · rintro ⟨e, he, hi⟩
    rw [incident_inl] at hi
    have := (mem_edgesOf A σ S e).1 he
    rw [← hi, ← this.2, Equiv.symm_apply_apply]; exact this.1
  · intro hj
    refine ⟨edgeAt A σ h (σ.symm i), (mem_edgesOf A σ S _).2 ⟨hj, rfl⟩, (incident_inl A i _).2 ?_⟩
    simp [edgeAt]

theorem bw_sum_univ (t : ℝ) : ∑ S : Finset (Fin n), bw t Finset.univ S = 1 := by
  rw [← Finset.powerset_univ]; exact bw_sum_one t _

theorem bw_mem_univ (t : ℝ) (j : Fin n) :
    ∑ S : Finset (Fin n), bw t Finset.univ S * (if j ∈ S then 1 else 0) = t := by
  rw [← Finset.powerset_univ]; exact bw_mem t (Finset.mem_univ j)

theorem bw_nonneg (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (s S : Finset (Fin n)) : 0 ≤ bw t s S := by
  unfold bw; exact mul_nonneg (pow_nonneg ht _) (pow_nonneg (by linarith) _)

theorem bw_pos (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (s S : Finset (Fin n)) : 0 < bw t s S := by
  unfold bw; exact mul_pos (pow_pos ht _) (pow_pos (by linarith) _)

theorem card_eq_sum (S : Finset (Fin n)) : (S.card : ℝ) = ∑ j, (if j ∈ S then (1:ℝ) else 0) := by
  rw [Finset.sum_boole]; simp

/-- Entropy of the product Bernoulli law. -/
theorem bw_entropy (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∑ S : Finset (Fin n), Real.negMulLog (bw t Finset.univ S) = n * binaryEntropy t := by
  have hcard : ∑ S : Finset (Fin n), bw t Finset.univ S * (S.card : ℝ) = n * t := by
    simp_rw [card_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [bw_mem_univ]
    simp
  have hterm : ∀ S : Finset (Fin n), Real.negMulLog (bw t Finset.univ S) =
      -(Real.log t) * (bw t Finset.univ S * (S.card : ℝ)) +
        Real.log (1 - t) * (bw t Finset.univ S * (S.card : ℝ)) -
        (n * Real.log (1 - t)) * bw t Finset.univ S := by
    intro S
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    unfold Real.negMulLog bw
    rw [Real.log_mul (pow_pos ht _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hle]
    ring
  rw [Finset.sum_congr rfl (fun S _ => hterm S), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcard, bw_sum_univ]
  unfold binaryEntropy Real.negMulLog
  ring

open Classical in
/-- The thinned law: pushforward of `π ⊗ Bernoulli(t)^n` under `(σ, S) ↦ {(σ j, j) : j ∈ S}`. -/
noncomputable def nu (t : ℝ) (M : Matching (supportGraph A)) : ℝ :=
  ∑ ω : Equiv.Perm (Fin n) × Finset (Fin n),
    if Phi0 A ω = M then piw A ω.1 * bw t Finset.univ ω.2 else 0

open Classical in
theorem nu_push (t : ℝ) (u : Matching (supportGraph A) → ℝ) :
    ∑ M, nu A t M * u M =
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S * u (Phi0 A (σ, S)) := by
  unfold nu
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun S _ => ?_))
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

theorem nu_mem (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    nu A t ∈ matchingLaws (supportGraph A) t := by
  classical
  refine ⟨⟨fun M => ?_, ?_⟩, fun v => ?_⟩
  · unfold nu
    exact Finset.sum_nonneg (fun ω _ => by
      split_ifs
      · exact mul_nonneg (piw_nonneg A hA _) (bw_nonneg t ht.le ht1.le _ _)
      · exact le_refl _)
  · have := nu_push A t (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp_rw [← Finset.mul_sum, bw_sum_univ, mul_one]
    exact piw_sum A hp
  · rw [nu_push]
    have key : ∀ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
        piw A σ * bw t Finset.univ S * covered (supportGraph A) (Phi0 A (σ, S)) v = piw A σ * t := by
      intro σ
      by_cases hσ : PosPerm A σ
      · rcases v with i | j
        · simp_rw [covered_Phi0_inl A σ _ hσ, mul_assoc, ← Finset.mul_sum, bw_mem_univ]
        · simp_rw [covered_Phi0_inr A σ _ hσ, mul_assoc, ← Finset.mul_sum, bw_mem_univ]
      · simp [piw_zero A hA hp σ hσ]
    simp_rw [key, ← Finset.sum_mul, piw_sum A hp, one_mul]

/-- The coordinate map of a permutation. -/
abbrev cc : Equiv.Perm (Fin n) → Fin n → Fin n := fun τ => ⇑τ

open Classical in
theorem nu_Phi0 (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (t : ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hσ : PosPerm A σ) :
    nu A t (Phi0 A (σ, S)) = bw t Finset.univ S * mass cc (piw A) S σ := by
  unfold nu
  rw [Fintype.sum_prod_type]
  calc _ = ∑ σ' : Equiv.Perm (Fin n), ∑ S' : Finset (Fin n),
        (if S = S' then (if agree cc S σ' σ then piw A σ' else 0) * bw t Finset.univ S else 0) := by
        refine Finset.sum_congr rfl (fun σ' _ => Finset.sum_congr rfl (fun S' _ => ?_))
        dsimp only
        by_cases hσ' : PosPerm A σ'
        · by_cases hS : S = S'
          · subst hS
            by_cases hag : agree cc S σ' σ
            · rw [if_pos ((Phi0_eq_iff A σ σ' S S hσ hσ').2 ⟨rfl, hag⟩), if_pos rfl, if_pos hag]
            · rw [if_neg (fun h => hag ((Phi0_eq_iff A σ σ' S S hσ hσ').1 h).2), if_pos rfl,
                if_neg hag, zero_mul]
          · rw [if_neg (fun h => hS ((Phi0_eq_iff A σ σ' S S' hσ hσ').1 h).1.symm), if_neg hS]
        · simp [piw_zero A hA hp σ' hσ']
    _ = _ := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [mass, ← Finset.sum_mul, mul_comm]

theorem fe_eq (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    freeEnergy (supportGraph A) (supportWeights A) (nu A t) =
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S *
        ((∑ j ∈ S, Real.log (A (σ j) j)) - Real.log (bw t Finset.univ S) -
          Real.log (mass cc (piw A) S σ)) := by
  unfold freeEnergy OAI.MatchingEntropy.entropy
  have h : ∑ M, Real.negMulLog (nu A t M) +
      ∑ M, nu A t M * Real.log (matchingWeight (supportGraph A) (supportWeights A) M) =
      ∑ M, nu A t M * (Real.log (matchingWeight (supportGraph A) (supportWeights A) M) -
        Real.log (nu A t M)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun M _ => ?_)
    unfold Real.negMulLog; ring
  rw [h, nu_push]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun S _ => ?_))
  by_cases hσ : PosPerm A σ
  · have hpos : 0 < piw A σ := (piw_pos A hA hp σ).2 hσ
    have hm : 0 < mass cc (piw A) S σ := hpos.trans_le (le_mass (c := cc) _ (piw_nonneg A hA) S σ)
    rw [weight_Phi0 A σ S hσ, nu_Phi0 A hA hp t σ S hσ, Real.log_prod (fun j _ => (hσ j).ne'),
      Real.log_mul (bw_pos t ht ht1 _ _).ne' hm.ne']
    ring
  · simp [piw_zero A hA hp σ hσ]

theorem sum_S (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ j ∈ S, f j = ∑ j, f j * (if j ∈ S then 1 else 0) := by
  simp [mul_ite]

theorem lower_fe (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    t * Real.log A.permanent + n * binaryEntropy t ≤
      freeEnergy (supportGraph A) (supportWeights A) (nu A t) := by
  classical
  rw [fe_eq A hA hp t ht ht1]
  set L : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ j, Real.log (A (σ j) j)
  set K : Finset (Fin n) → ℝ := Kf cc (piw A)
  have P1 : ∀ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S *
      (∑ j ∈ S, Real.log (A (σ j) j)) = piw A σ * (t * L σ) := by
    intro σ
    rw [Finset.sum_congr rfl (fun S _ => by rw [sum_S S, Finset.mul_sum])]
    rw [Finset.sum_comm]
    simp only [L, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := bw_mem_univ (n := n) t j
    calc _ = piw A σ * Real.log (A (σ j) j) *
          ∑ S : Finset (Fin n), bw t Finset.univ S * (if j ∈ S then 1 else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => ?_); ring
      _ = _ := by rw [this]; ring
  have P2 : ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S *
      Real.log (bw t Finset.univ S) = -(n * binaryEntropy t) := by
    rw [← bw_entropy t ht ht1]
    have : ∀ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S *
        Real.log (bw t Finset.univ S) =
        piw A σ * (-∑ S : Finset (Fin n), Real.negMulLog (bw t Finset.univ S)) := by
      intro σ
      rw [neg_eq_neg_one_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      unfold Real.negMulLog; ring
    simp_rw [this, ← Finset.sum_mul, piw_sum A hp, one_mul]
  have P3 : ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S *
      Real.log (mass cc (piw A) S σ) = ∑ S : Finset (Fin n), bw t Finset.univ S * K S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    simp only [K, Kf, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_); ring
  have hsplit : ∀ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S *
      ((∑ j ∈ S, Real.log (A (σ j) j)) - Real.log (bw t Finset.univ S) -
        Real.log (mass cc (piw A) S σ)) =
      ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S * (∑ j ∈ S, Real.log (A (σ j) j)) -
      ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S * Real.log (bw t Finset.univ S) -
      ∑ S : Finset (Fin n), piw A σ * bw t Finset.univ S * Real.log (mass cc (piw A) S σ) := by
    intro σ
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_); ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, P2, P3]
  simp_rw [P1]
  -- Shearer for the submodular set function `-K`
  have hsh := shearer_setfun (ι := Fin n) t ht.le ht1.le Finset.univ (fun S => -K S)
    (by simp only [K]; rw [Kf_empty _ (piw_sum A hp), neg_zero])
    (fun X Y _ _ => by
      have := Kf_supermod (c := cc) (piw A) (piw_nonneg A hA) (piw_sum A hp) X Y
      simp only [K]; linarith)
  rw [Finset.powerset_univ] at hsh
  have hK : K Finset.univ = ∑ σ, piw A σ * Real.log (piw A σ) := by
    simp only [K, Kf]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [mass_univ (fun a b h => Equiv.coe_fn_injective h)]
  have hfin : ∑ σ : Equiv.Perm (Fin n), piw A σ * (L σ - Real.log (piw A σ)) =
      Real.log A.permanent := by
    have : ∀ σ, piw A σ * (L σ - Real.log (piw A σ)) = piw A σ * Real.log A.permanent := by
      intro σ
      by_cases hσ : PosPerm A σ
      · have hprod : 0 < ∏ j, A (σ j) j := Finset.prod_pos (fun j _ => hσ j)
        simp only [L]
        rw [← Real.log_prod (fun j _ => (hσ j).ne'), piw, Real.log_div hprod.ne' hp.ne']
        ring
      · simp [piw_zero A hA hp σ hσ]
    simp_rw [this, ← Finset.sum_mul, piw_sum A hp, one_mul]
  have e1 : ∑ σ : Equiv.Perm (Fin n), piw A σ * (t * L σ) =
      t * ∑ σ, piw A σ * L σ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun σ _ => ?_); ring
  have e2 : ∑ σ : Equiv.Perm (Fin n), piw A σ * (L σ - Real.log (piw A σ)) =
      ∑ σ, piw A σ * L σ - ∑ σ, piw A σ * Real.log (piw A σ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun σ _ => ?_); ring
  have e3 : ∑ S : Finset (Fin n), bw t Finset.univ S * -K S = -∑ S, bw t Finset.univ S * K S := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun S _ => ?_); ring
  rw [e3, hK] at hsh
  rw [e1]
  nlinarith

end lower

end INTERP
end DetPermanentApprox.Main

-- ===== part: upperTS =====

open Filter Topology

namespace DetPermanentApprox.Main
namespace INTERP

theorem F_le_Phi {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (hs : TotalSupport A)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (θ : Vertex n → ℝ) : F A t ≤ Phi A t θ := by
  obtain ⟨θt, hmin⟩ := (lemma_2_3 hn A hA hp hs t ht ht1).1
  rw [((lemma_2_3 hn A hA hp hs t ht ht1).2 θt hmin).2]
  exact hmin θ

theorem upper_TS {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (hs : TotalSupport A)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    F A t ≤ t * Real.log A.permanent + 2 * n * binaryEntropy t := by
  have hc : (0:ℝ) ≤ 2 * n := by positivity
  have := upper_of_steps (F A) (2 * n) (Real.log A.permanent) hc ?_ ?_ t ht ht1
  · simpa [hb, binaryEntropy] using this
  · -- finite differences (2.8) with (2.5)
    intro t s ht hts hs1
    have hs0 : 0 < s := by linarith
    obtain ⟨θs, hmin⟩ := (lemma_2_3 hn A hA hp hs s hs0 hs1).1
    have hFs := ((lemma_2_3 hn A hA hp hs s hs0 hs1).2 θs hmin).2
    have hFt := F_le_Phi hn A hA hp hs t ht (by linarith) θs
    have hL := (lemma_2_4 hn A hA hp hs s hs0 hs1 θs hmin).2
    unfold Phi dualObjective at hFs hFt
    set L := Real.log (Z (supportGraph A) (fieldWeights (supportGraph A) (supportWeights A) θs))
    set S := ∑ v, θs v
    have e1 : 1 / t - 1 / s = (s - t) / (t * s) := by field_simp
    have hd : 0 ≤ 1 / t - 1 / s := by rw [e1]; exact div_nonneg (by linarith) (by positivity)
    have h1 : F A t / t ≤ (L - t * S) / t := div_le_div_of_nonneg_right hFt ht.le
    have h2 : F A s / s = (L - s * S) / s := by rw [hFs]
    have h3 : (L - t * S) / t - (L - s * S) / s = (1 / t - 1 / s) * L := by
      field_simp; ring
    have h4 : (1 / t - 1 / s) * L ≤ (1 / t - 1 / s) * (-2 * n * Real.log (1 - s)) :=
      mul_le_mul_of_nonneg_left hL hd
    nlinarith
  · -- endpoint bound (2.10) via the dual with constant fields
    intro δ hδ
    have hw : ∀ e, 0 ≤ supportWeights A e := fun e => hA _ _
    set Zw := Z (supportGraph A) (supportWeights A)
    have hZw : 1 ≤ Zw := one_le_Z _ _ hw
    set P := A.permanent
    have hx : 0 < P * (Real.exp (δ / 2) - 1) / Zw := by
      have : 1 < Real.exp (δ / 2) := Real.one_lt_exp_iff.mpr (by linarith)
      apply div_pos (mul_pos hp (by linarith)) (by linarith)
    set Λ := max 0 (-Real.log (P * (Real.exp (δ / 2) - 1) / Zw) / 2)
    have hΛ : 0 ≤ Λ := le_max_left _ _
    have hexp : Real.exp (-2 * Λ) ≤ P * (Real.exp (δ / 2) - 1) / Zw := by
      rw [← Real.exp_log hx]
      apply Real.exp_le_exp.mpr
      have := le_max_right 0 (-Real.log (P * (Real.exp (δ / 2) - 1) / Zw) / 2)
      linarith
    -- value of the dual at constant fields
    have hbound : ∀ b, 0 < b → b < 1 → F A b ≤ 2 * n * Λ * (1 - b) + (Real.log P + δ / 2) := by
      intro b hb0 hb1
      have hF := F_le_Phi hn A hA hp hs b hb0 hb1 (fun _ => Λ)
      unfold Phi dualObjective at hF
      have hfw : fieldWeights (supportGraph A) (supportWeights A) (fun _ => Λ) =
          fun e => supportWeights A e * Real.exp (2 * Λ) := funext (fieldWeights_const A Λ)
      rw [hfw] at hF
      have hsum : ∑ _v : Vertex n, Λ = 2 * n * Λ := by
        simp [Finset.sum_const, Finset.card_univ]; left; ring
      rw [hsum] at hF
      set c := Real.exp (2 * Λ)
      have hc1 : 1 ≤ c := Real.one_le_exp (by linarith)
      have hZ := Z_scale_le A hA hn c hc1
      have hcn : c ^ (n - 1) = c ^ n / c := by
        rw [eq_div_iff (by positivity), ← pow_succ, Nat.sub_add_cancel hn]
      have hcpos : 0 < c := by positivity
      have hZpos : 0 < Z (supportGraph A) (fun e => supportWeights A e * c) :=
        lt_of_lt_of_le one_pos (one_le_Z _ _ (fun e => mul_nonneg (hw e) hcpos.le))
      have hinner : P + Zw / c ≤ P * Real.exp (δ / 2) := by
        have : Zw / c = Zw * Real.exp (-2 * Λ) := by
          simp only [c, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
        rw [this]
        have := mul_le_mul_of_nonneg_left hexp (by linarith : (0:ℝ) ≤ Zw)
        rw [mul_div_cancel₀ _ (by linarith : (Zw:ℝ) ≠ 0)] at this
        nlinarith
      have hpos2 : 0 < P + Zw / c := by positivity
      have hlog : Real.log (Z (supportGraph A) (fun e => supportWeights A e * c)) ≤
          2 * n * Λ + (Real.log P + δ / 2) := by
        have h1 : Z (supportGraph A) (fun e => supportWeights A e * c) ≤ c ^ n * (P + Zw / c) := by
          rw [hcn] at hZ
          calc _ ≤ c ^ n * P + c ^ n / c * Zw := hZ
            _ = _ := by ring
        have h2 := Real.log_le_log hZpos h1
        rw [Real.log_mul (by positivity) hpos2.ne', Real.log_pow] at h2
        have h3 : Real.log (P + Zw / c) ≤ Real.log P + δ / 2 := by
          have := Real.log_le_log hpos2 hinner
          rwa [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at this
        have h4 : Real.log c = 2 * Λ := Real.log_exp _
        rw [h4] at h2
        nlinarith
      nlinarith
    have hlim : Tendsto (fun b : ℝ => 2 * n * Λ * (1 - b)) (𝓝[<] (1 : ℝ)) (𝓝 (2 * n * Λ * (1 - 1))) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul
        (continuous_const.sub continuous_id)).tendsto 1)
    have ev1 : ∀ᶠ b in 𝓝[<] (1 : ℝ), 2 * n * Λ * (1 - b) < δ / 2 :=
      hlim.eventually (gt_mem_nhds (by simp; linarith))
    have ev2 : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
    filter_upwards [ev1, ev2] with b hb1 hb2
    have := hbound b hb2.1 hb2.2
    linarith

theorem F_le_F_prune {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : F A t ≤ F (prune A) t := by
  have hA' := prune_nonneg A hA
  have hp' : 0 < (prune A).permanent := by rw [permanent_prune A hA]; exact hp
  have hs' := totalSupport_prune A
  obtain ⟨θ, hθ⟩ := (lemma_2_3 hn (prune A) hA' hp' hs' t ht ht1).1
  have hg := ((lemma_2_3 hn (prune A) hA' hp' hs' t ht ht1).2 θ hθ).1
  obtain ⟨ν0, hν0, -⟩ := extend_prune A t _ hg
  unfold F interpolation
  apply csSup_le (Set.Nonempty.image _ ⟨ν0, hν0⟩)
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨ν', hν', heq⟩ := restrict_prune A hA t ht ν hν
  rw [← heq]
  exact le_csSup (bddAbove_freeEnergy _ _ _) (Set.mem_image_of_mem _ hν')

theorem upper {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    F A t ≤ t * Real.log A.permanent + 2 * n * binaryEntropy t := by
  have hA' := prune_nonneg A hA
  have hper := permanent_prune A hA
  have hp' : 0 < (prune A).permanent := by rw [hper]; exact hp
  have := upper_TS hn (prune A) hA' hp' (totalSupport_prune A) t ht ht1
  rw [hper] at this
  exact (F_le_F_prune hn A hA hp t ht ht1).trans this

end INTERP
end DetPermanentApprox.Main

open DetPermanentApprox.Main in
theorem solution {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    t * Real.log A.permanent + n * binaryEntropy t ≤ F A t ∧
      F A t ≤ t * Real.log A.permanent + 2 * n * binaryEntropy t := by
  refine ⟨?_, INTERP.upper hn A hA hp t ht ht1⟩
  exact (INTERP.lower_fe A hA hp t ht ht1).trans
    (le_csSup (INTERP.bddAbove_freeEnergy _ _ _) (Set.mem_image_of_mem _ (INTERP.nu_mem A hA hp t ht ht1)))
