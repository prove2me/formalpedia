-- Prove2me | solution 1 for OracleSNARG.PublicLB.pairwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:40:58.553536+00:00
-- url     : https://prove2.me/submissions/647f9162-9a99-421b-a724-7ea06ebb5215

import Mathlib
import Definitions.hex_05.hex_39.Def_OracleSNARG_PublicLB_ProofObjects

section
set_option autoImplicit false

namespace OracleSNARG.PublicLB
open OracleSNARG.PublicLB

theorem chk_pairwise_bound (n k ℓ : ℕ) (hk : 2 ^ k = 2 * ℓ) (H : PMF (Hash n k))
    (hH : IsPairwiseIndep H) (x : Fin n → Bool) (B : Finset (Fin n → Bool)) (hxB : x ∉ B)
    (hB : B.card ≤ ℓ) :
    ((2 : ℝ) ^ k)⁻¹ - (B.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ ^ 2 ≤
        (H.toOuterMeasure {h | h x = (fun _ => false) ∧
          ∀ u ∈ B, h u ≠ (fun _ => false)}).toReal ∧
      1 / (4 * (ℓ : ℝ)) ≤
        (H.toOuterMeasure {h | h x = (fun _ => false) ∧
          ∀ u ∈ B, h u ≠ (fun _ => false)}).toReal := by
  classical
  set E : Set (Hash n k) := {h | h x = (fun _ => false) ∧ ∀ u ∈ B, h u ≠ (fun _ => false)} with hE
  set p : ENNReal := ((2 : ENNReal) ^ k)⁻¹ with hp
  have hA : H.toOuterMeasure {h | h x = fun _ => false} = p := hH.1 x _
  have hAu : ∀ u ∈ B, H.toOuterMeasure {h | h x = (fun _ => false) ∧ h u = fun _ => false} = p ^ 2 := by
    intro u hu
    exact hH.2 x u (fun h => hxB (h ▸ hu)) _ _
  have key : p ≤ H.toOuterMeasure E + (B.card : ENNReal) * p ^ 2 := by
    refine le_trans hA.symm.le ?_
    simp only [PMF.toOuterMeasure_apply_fintype]
    have : ∀ h : Hash n k, ({h | h x = fun _ => false} : Set (Hash n k)).indicator H h ≤
        E.indicator H h + ∑ u ∈ B, ({h | h x = (fun _ => false) ∧ h u = fun _ => false} :
          Set (Hash n k)).indicator H h := by
      intro h
      by_cases h1 : h x = fun _ => false
      · by_cases h2 : ∀ u ∈ B, h u ≠ fun _ => false
        · have : h ∈ E := ⟨h1, h2⟩
          simp [Set.indicator_of_mem this, Set.indicator_of_mem (show h ∈ {h | h x = fun _ => false} from h1)]
        · push Not at h2
          obtain ⟨u, hu, hu2⟩ := h2
          have hm : h ∈ {h | h x = (fun _ => false) ∧ h u = fun _ => false} := ⟨h1, hu2⟩
          calc ({h | h x = fun _ => false} : Set (Hash n k)).indicator H h = H h := Set.indicator_of_mem (show h ∈ {h | h x = fun _ => false} from h1) _
            _ = ({h | h x = (fun _ => false) ∧ h u = fun _ => false} : Set (Hash n k)).indicator H h :=
                (Set.indicator_of_mem hm _).symm
            _ ≤ _ := le_trans (Finset.single_le_sum (f := fun u => ({h | h x = (fun _ => false) ∧ h u = fun _ => false} : Set (Hash n k)).indicator H h) (fun _ _ => bot_le) hu) le_add_self
      · simp [Set.indicator_of_notMem (show h ∉ {h | h x = fun _ => false} from h1)]
    calc _ ≤ ∑ h, (E.indicator H h + ∑ u ∈ B, ({h | h x = (fun _ => false) ∧ h u = fun _ => false} : Set (Hash n k)).indicator H h) := Finset.sum_le_sum (fun h _ => this h)
      _ = ∑ h, E.indicator H h + ∑ u ∈ B, ∑ h, ({h | h x = (fun _ => false) ∧ h u = fun _ => false} : Set (Hash n k)).indicator H h := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = _ := by
          congr 1
          have hsum : ∀ u ∈ B, ∑ h, ({h | h x = (fun _ => false) ∧ h u = fun _ => false} :
              Set (Hash n k)).indicator H h = p ^ 2 := by
            intro u hu
            rw [← PMF.toOuterMeasure_apply_fintype]; exact hAu u hu
          rw [Finset.sum_congr rfl hsum]
          simp
  have h1 : H.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff H Set.univ).2 (by simp)
  have hfin : H.toOuterMeasure E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (h1 ▸ MeasureTheory.OuterMeasure.mono _ (Set.subset_univ E))
  have hp_ne : p ≠ ⊤ := by simp [hp]; 
  have hp2 : p ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hp_ne
  have hreal : p.toReal ≤ (H.toOuterMeasure E).toReal + (B.card : ℝ) * p.toReal ^ 2 := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.mul_ne_top (by simp) hp2⟩) key
    rwa [ENNReal.toReal_add hfin (ENNReal.mul_ne_top (by simp) hp2), ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_natCast] at this
  have hpr : p.toReal = ((2 : ℝ) ^ k)⁻¹ := by
    simp [hp, ENNReal.toReal_inv, ENNReal.toReal_pow]
  rw [hpr] at hreal
  refine ⟨by linarith, ?_⟩
  have hℓ : (0 : ℝ) < ℓ := by
    have : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with h0 | h0
      · subst h0; simp at hk
      · exact h0
    exact_mod_cast this
  have h2k : ((2 : ℝ) ^ k) = 2 * ℓ := by exact_mod_cast hk
  rw [h2k] at hreal
  have hBr : (B.card : ℝ) ≤ ℓ := by exact_mod_cast hB
  have hq : ((2 * (ℓ:ℝ))⁻¹) ^ 2 ≥ 0 := by positivity
  have e1 : (2 * (ℓ:ℝ))⁻¹ - (ℓ:ℝ) * ((2 * (ℓ:ℝ))⁻¹) ^ 2 = 1 / (4 * ℓ) := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right hBr hq]

end OracleSNARG.PublicLB
end

theorem solution : type_of% @OracleSNARG.PublicLB.chk_pairwise_bound := @OracleSNARG.PublicLB.chk_pairwise_bound
