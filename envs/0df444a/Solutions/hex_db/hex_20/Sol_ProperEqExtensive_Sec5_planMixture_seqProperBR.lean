-- Prove2me | solution 1 for ProperEqExtensive.Sec5.planMixture_seqProperBR
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:53:41.397162+00:00
-- url     : https://prove2.me/submissions/0d86ce34-3f24-4fb2-90f7-13e737439298

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained
import Theorems.hex_f5.hex_47.Thm_ProperEqExtensive_Sec21_seqPoly_eq_hull

namespace ProperEqExtensive.PMX

open ProperEqExtensive TFDP Classical

variable (T : TFDP)

lemma pure_mem {s : Fin T.m → ℝ} (hs : s ∈ T.pure) : s ∈ T.seqPoly ∧ ∀ τ, s τ = 0 ∨ s τ = 1 := by
  unfold TFDP.pure at hs
  rw [Finset.mem_image] at hs
  obtain ⟨b, hb, rfl⟩ := hs
  refine ⟨(Finset.mem_filter.1 hb).2, fun τ => ?_⟩
  unfold TFDP.toReal; split_ifs <;> simp

lemma ip_le_ustar (u : Fin T.m → ℝ) {y : Fin T.m → ℝ} (hy : y ∈ T.seqPoly) (τ : Fin T.m)
    (hyτ : y τ = 1) : ip u y ≤ T.ustar u τ := by
  obtain ⟨x, -, -, hval, hmax⟩ := Sec4.ustar_attained T u τ
  rw [← hval]; exact hmax y hy hyτ

lemma pure_attains (u : Fin T.m → ℝ) (σ : Fin T.m) :
    ∃ s ∈ T.pureThrough σ, ip u s = T.ustar u σ := by
  obtain ⟨x, hx, hxσ, hval, -⟩ := Sec4.ustar_attained T u σ
  have hx' := hx
  rw [Sec21.seqPoly_eq_hull, Finset.mem_convexHull] at hx'
  obtain ⟨w, hw0, hw1, hcm⟩ := hx'
  have hxe : x = ∑ s ∈ T.pure, w s • s := by
    rw [← hcm, Finset.centerMass, hw1, inv_one, one_smul]; simp
  by_contra hno
  push_neg at hno
  -- every pure plan through σ is strictly worse
  have hlt : ∀ s ∈ T.pure, s σ = 1 → ip u s < T.ustar u σ := fun s hs hsσ =>
    lt_of_le_of_ne (ip_le_ustar T u (pure_mem T hs).1 σ hsσ)
      (hno s (Finset.mem_filter.2 ⟨hs, hsσ⟩))
  have hcoord : ∀ τ, x τ = ∑ s ∈ T.pure, w s * s τ := fun τ => by
    conv_lhs => rw [hxe]
    simp [Finset.sum_apply]
  have hip : ip u x = ∑ s ∈ T.pure, w s * ip u s := by
    unfold ip
    simp_rw [hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun τ _ => by ring
  -- weights sit on plans through σ
  have hzero : ∀ s ∈ T.pure, 0 < w s → s σ = 1 := by
    intro s hs hws
    have hsum : ∑ t ∈ T.pure, w t * (1 - t σ) = 0 := by
      have : ∑ t ∈ T.pure, w t * (1 - t σ) = ∑ t ∈ T.pure, w t - ∑ t ∈ T.pure, w t * t σ := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [this, hw1, ← hcoord, hxσ]; ring
    have hnn : ∀ t ∈ T.pure, 0 ≤ w t * (1 - t σ) := fun t ht => by
      rcases (pure_mem T ht).2 σ with h | h <;> rw [h] <;> nlinarith [hw0 t ht]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum s hs
    rcases (pure_mem T hs).2 σ with h | h
    · rw [h] at this; nlinarith
    · exact h
  obtain ⟨s0, hs0, hws0⟩ : ∃ s ∈ T.pure, 0 < w s := by
    by_contra hh; push_neg at hh
    have : ∑ s ∈ T.pure, w s ≤ 0 := Finset.sum_nonpos hh
    linarith
  have hstrict : ∑ s ∈ T.pure, w s * ip u s < ∑ s ∈ T.pure, w s * T.ustar u σ := by
    apply Finset.sum_lt_sum
    · intro s hs
      rcases (hw0 s hs).lt_or_eq with h | h
      · exact mul_le_mul_of_nonneg_left (hlt s hs (hzero s hs h)).le (hw0 s hs)
      · rw [← h]; simp
    · exact ⟨s0, hs0, mul_lt_mul_of_pos_left (hlt s0 hs0 (hzero s0 hs0 hws0)) hws0⟩
  rw [← Finset.sum_mul, hw1, one_mul, ← hip, hval] at hstrict
  exact lt_irrefl _ hstrict

lemma exists_consistent {α : Type} [Fintype α] (u : α → ℝ) :
    ∃ ρ : α ≃ Fin (Fintype.card α), ∀ a b, u b < u a → ρ a < ρ b := by
  let e := Fintype.equivFin α
  let f : Fin (Fintype.card α) → ℝ := fun k => - u (e.symm k)
  let σ := Tuple.sort f
  refine ⟨e.trans σ.symm, fun a b hab => ?_⟩
  have hm := Tuple.monotone_sort f
  by_contra hn
  push_neg at hn
  have h1 : f (σ (σ.symm (e b))) ≤ f (σ (σ.symm (e a))) := hm hn
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  simp only [f, Equiv.symm_apply_apply] at h1
  linarith

lemma tail_bound (m K : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    ∑ k : Fin m, (if K < (k : ℕ) then η ^ (k : ℕ) else 0) ≤ 2 * η * η ^ K := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if K < n then η ^ n else 0) m, ← Finset.sum_filter]
  have hsub : (Finset.range m).filter (fun n => K < n) ⊆ Finset.Ico (K + 1) (max m (K + 1)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_Ico]; omega
  calc ∑ n ∈ (Finset.range m).filter (fun n => K < n), η ^ n
      ≤ ∑ n ∈ Finset.Ico (K + 1) (max m (K + 1)), η ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg h0 _)
    _ ≤ η ^ (K + 1) / (1 - η) := geom_sum_Ico_le_of_lt_one h0 (by linarith)
    _ ≤ 2 * η * η ^ K := by
        rw [div_le_iff₀ (by linarith), pow_succ]
        have : 0 ≤ η ^ K * η := mul_nonneg (pow_nonneg h0 _) h0
        nlinarith

theorem main (u : Fin T.m → ℝ) :
    (∀ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ),
      (∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ) →
      (∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        T.IsSeqProperBR u ε
          (fun τ => (∑ σ, (ε / 2) ^ (π σ : ℕ) * b σ τ) / ∑ σ, (ε / 2) ^ (π σ : ℕ))) ∧
    ∃ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ),
      (∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ) ∧
      (∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ) := by
  constructor
  · intro π b hb hπ ε hε hε1
    set η := ε / 2 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 / 2 := by rw [hη]; linarith
    set Z := ∑ σ, η ^ (π σ : ℕ) with hZ
    have hbs : ∀ σ, b σ ∈ T.seqPoly ∧ ∀ τ, b σ τ = 0 ∨ b σ τ = 1 := fun σ =>
      pure_mem T (Finset.mem_filter.1 (hb σ).1).1
    have hbσ : ∀ σ, b σ σ = 1 := fun σ => (Finset.mem_filter.1 (hb σ).1).2
    have hw : ∀ σ, 0 < η ^ (π σ : ℕ) := fun σ => pow_pos hη0 _
    have hZpos : 0 < Z := Finset.sum_pos (fun σ _ => hw σ) ⟨T.root, Finset.mem_univ _⟩
    have hN0 : ∀ τ, 0 ≤ ∑ σ, η ^ (π σ : ℕ) * b σ τ := fun τ =>
      Finset.sum_nonneg fun σ _ => mul_nonneg (hw σ).le (by rcases (hbs σ).2 τ with h | h <;> simp [h])
    have hNlow : ∀ τ, η ^ (π τ : ℕ) ≤ ∑ σ, η ^ (π σ : ℕ) * b σ τ := fun τ => by
      have := Finset.single_le_sum (f := fun σ => η ^ (π σ : ℕ) * b σ τ)
        (fun σ _ => mul_nonneg (hw σ).le (by rcases (hbs σ).2 τ with h | h <;> simp [h]))
        (Finset.mem_univ τ)
      simpa [hbσ τ] using this
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · show (∑ σ, η ^ (π σ : ℕ) * b σ T.root) / Z = 1
      rw [div_eq_one_iff_eq hZpos.ne']
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [(hbs σ).1.1, mul_one]
    · intro j
      show (∑ σ, η ^ (π σ : ℕ) * b σ (T.parent j)) / Z =
        ∑ a ∈ T.acts j, (∑ σ, η ^ (π σ : ℕ) * b σ a) / Z
      rw [← Finset.sum_div]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_sum, ← (hbs σ).1.2.1 j]
    · intro τ; exact div_nonneg (hN0 τ) hZpos.le
    · intro τ; exact div_pos (lt_of_lt_of_le (hw τ) (hNlow τ)) hZpos
    · intro τ τ' hlt
      show (∑ σ, η ^ (π σ : ℕ) * b σ τ) / Z ≤ ε * ((∑ σ, η ^ (π σ : ℕ) * b σ τ') / Z)
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hZpos]
      -- only plans ranked after τ' reach τ
      have hupper : ∑ σ, η ^ (π σ : ℕ) * b σ τ ≤
          ∑ σ, (if (π τ' : ℕ) < (π σ : ℕ) then η ^ (π σ : ℕ) else 0) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rcases (hbs σ).2 τ with h | h
        · rw [h, mul_zero]; split_ifs <;> simp [(hw σ).le]
        · have hle : T.ustar u σ ≤ T.ustar u τ := by
            rw [← (hb σ).2]; exact ip_le_ustar T u (hbs σ).1 τ h
          have := hπ σ τ' (lt_of_le_of_lt hle hlt)
          rw [if_pos (Fin.lt_def.1 this), h, mul_one]
      have hre : ∑ σ, (if (π τ' : ℕ) < (π σ : ℕ) then η ^ (π σ : ℕ) else 0) =
          ∑ k : Fin T.m, (if (π τ' : ℕ) < (k : ℕ) then η ^ (k : ℕ) else 0) :=
        Equiv.sum_comp π (fun k : Fin T.m => if (π τ' : ℕ) < (k : ℕ) then η ^ (k : ℕ) else 0)
      have htail := tail_bound T.m (π τ' : ℕ) η hη0.le hη1
      have hεη : 2 * η = ε := by rw [hη]; ring
      calc ∑ σ, η ^ (π σ : ℕ) * b σ τ ≤ 2 * η * η ^ (π τ' : ℕ) := by linarith
        _ ≤ ε * ∑ σ, η ^ (π σ : ℕ) * b σ τ' := by
          rw [hεη]; exact mul_le_mul_of_nonneg_left (hNlow τ') hε.le
  · obtain ⟨ρ, hρ⟩ := exists_consistent (fun σ => T.ustar u σ)
    refine ⟨ρ.trans (finCongr (Fintype.card_fin T.m)), fun σ => Classical.choose (pure_attains T u σ),
      fun σ => (Classical.choose_spec (pure_attains T u σ)), fun σ σ' h => ?_⟩
    have := hρ σ' σ h
    rw [Fin.lt_def] at this ⊢
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    exact this

end ProperEqExtensive.PMX

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) :
    (∀ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ),
      (∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ) →
      (∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        T.IsSeqProperBR u ε
          (fun τ => (∑ σ, (ε / 2) ^ (π σ : ℕ) * b σ τ) / ∑ σ, (ε / 2) ^ (π σ : ℕ))) ∧
    ∃ (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ),
      (∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ) ∧
      (∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ) :=
  ProperEqExtensive.PMX.main T u
