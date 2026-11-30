-- Prove2me | solution 1 for GlobalTheory.CycFr.associated_trace_and_lvl_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:16.718898+00:00
-- url     : https://prove2.me/submissions/fce36646-12d3-406b-970c-e68c9b066b6a

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_c9.hex_63.Thm_GlobalTheory_CycFr_TraceOnePlusX_dvd_iff_toZMod
import Theorems.hex_ba.hex_58.Thm_GlobalTheory_CycFr_TraceOnePlusX_torsion_inj
import Theorems.hex_dc.hex_5a.Thm_GlobalTheory_CycFr_TraceOnePlusX_image_eq
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_CycFr_TraceOnePlusX_sum_choose_eq_zero
import Theorems.hex_7d.hex_e3.Thm_GlobalTheory_CycFr_TraceOnePlusX_isUnit_sum_choose
import Theorems.hex_fb.hex_cc.Thm_GlobalTheory_CycFr_act_one_add_X
import Theorems.hex_d2.hex_db.Thm_GlobalTheory_CycFr_bin_nat
import Theorems.hex_8b.hex_42.Thm_GlobalTheory_CycFr_dvd_bin_sub
import Theorems.hex_1a.hex_c4.Thm_GlobalTheory_CycFr_mul_lvl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr
open TraceOnePlusX
namespace GlobalTheory.CycFr
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] [Algebra ℤ_[l] O] (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) :
    Associated (1 - (l : O⟦X⟧) + ∑ δ ∈ D, act O (δ : ℤ_[l]) (1 + X)) (X ^ (l - 1)) ∧
      lvl l O 0 ∣ 1 + ∑ δ ∈ D, act O (δ : ℤ_[l]) (1 + X) := by
  have hp : l.Prime := Fact.out
  have h2 := hp.two_le
  simp_rw [act_one_add_X]
  constructor
  · have hco : ∀ k, k ≠ 0 → coeff k (1 - (l : O⟦X⟧) + ∑ δ ∈ D, bin O (δ : ℤ_[l])) =
        algebraMap ℤ_[l] O (∑ δ ∈ D, Ring.choose (δ : ℤ_[l]) k) := by
      intro k hk
      have e : (1 - (l : O⟦X⟧)) = C (1 - (l : O)) := by simp
      rw [e, map_add, coeff_C, if_neg hk, zero_add, map_sum, map_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [binomialSeries_coeff, Algebra.smul_def, mul_one]
    obtain ⟨g, hg⟩ : (X : O⟦X⟧) ^ (l - 1) ∣ 1 - (l : O⟦X⟧) + ∑ δ ∈ D, bin O (δ : ℤ_[l]) := by
      rw [X_pow_dvd_iff]
      intro m hm
      by_cases h0 : m = 0
      · subst h0
        simp [bin, binomialSeries_constantCoeff, hc, Nat.cast_sub hp.one_le]
      · rw [hco m h0, sum_choose_eq_zero D hl hc hD m h0 hm, map_zero]
    have hu : IsUnit g := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_X_pow_mul g (l - 1) 0, ← hg, zero_add, hco _ (by omega)]
      exact (isUnit_sum_choose D hl hc hD).map _
    rw [hg]
    exact associated_mul_unit_left _ _ hu
  · have hq : lvl l O 0 ∣ (1 + X : O⟦X⟧) ^ l ^ 1 - 1 := Dvd.intro_left _ (mul_lvl 0)
    have h1 : lvl l O 0 ∣ ∑ δ ∈ D, (bin O (δ : ℤ_[l]) -
        (1 + X) ^ (PadicInt.toZMod (δ : ℤ_[l])).val) := by
      refine Finset.dvd_sum fun δ _ => hq.trans ?_
      rw [← bin_nat (l := l) (PadicInt.toZMod (δ : ℤ_[l])).val]
      apply dvd_bin_sub
      rw [pow_one, dvd_iff_toZMod, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have h3 : 1 + ∑ δ ∈ D, (1 + X : O⟦X⟧) ^ (PadicInt.toZMod (δ : ℤ_[l])).val = lvl l O 0 := by
      rw [← Finset.sum_image (s := D) (g := fun δ : ℤ_[l]ˣ => PadicInt.toZMod (δ : ℤ_[l]))
        (f := fun x : ZMod l => (1 + X : O⟦X⟧) ^ x.val)
        (fun u hu v hv h => torsion_inj hl u v (hD u hu) (hD v hv) h), image_eq D hl hc hD]
      have := Finset.add_sum_erase Finset.univ (fun x : ZMod l => (1 + X : O⟦X⟧) ^ x.val)
        (Finset.mem_univ 0)
      simp only [ZMod.val_zero, pow_zero] at this
      rw [this, lvl]
      simp only [pow_zero, pow_one]
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
      · intro x _ y _ h; exact ZMod.val_injective l h
      · intro i hi; exact ⟨(i : ZMod l), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)⟩
      · intro x _; rfl
    rw [Finset.sum_sub_distrib] at h1
    have := dvd_add h1 (dvd_refl _)
    convert this using 1
    rw [← h3]; ring
end GlobalTheory.CycFr
