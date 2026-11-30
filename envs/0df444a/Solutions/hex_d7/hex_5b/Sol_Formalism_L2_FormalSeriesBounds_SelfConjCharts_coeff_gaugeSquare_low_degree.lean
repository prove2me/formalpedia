-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.coeff_gaugeSquare_low_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:33:10.858886+00:00
-- url     : https://prove2.me/submissions/023a89e8-54ff-41c8-be0e-18cb96d9df69

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
import Theorems.hex_f6.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_iota_inj
import Theorems.hex_b9.hex_3b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_X_mul_rho
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_51.hex_7d.Thm_Formalism_L2_FormalSeriesBounds_coeff_subst_rename_inj
import Theorems.hex_89.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_fin_two_eq_zero_or_eq_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution (X : RawChart C d I κ)
    (hax : ∀ e : Fin 2 × κ →₀ ℕ, (∀ s ∈ e.support, s.1 ≠ 1) → coeff e X.h = 0) (e : Fin 2 × κ →₀ ℕ)
    (he : zdeg e < 2) : coeff e (h2 X) = 0 := by
  unfold h2
  rw [map_add, map_sum]
  by_cases h0 : ∀ i, e (1, i) = 0
  · rw [Finset.sum_eq_zero fun i _ => coeff_X_mul_rho i _ e (h0 i), add_zero]
    apply hax
    rintro ⟨g, i⟩ hs hg
    simp only at hg
    subst hg
    exact (Finsupp.mem_support_iff.1 hs) (h0 i)
  · push Not at h0
    obtain ⟨i0, hi0⟩ := h0
    have hsum : e (1, i0) + ∑ i ∈ Finset.univ.erase i0, e (1, i) = zdeg e :=
      Finset.add_sum_erase Finset.univ (fun i => e (1, i)) (Finset.mem_univ i0)
    have h1 : e (1, i0) = 1 := by omega
    have hrest : ∑ i ∈ Finset.univ.erase i0, e (1, i) = 0 := by omega
    have hoth : ∀ i, i ≠ i0 → e (1, i) = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff.1 hrest) i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    rw [Finset.sum_eq_single i0 (fun i _ hi => coeff_X_mul_rho i _ e (hoth i hi))
      (fun h => absurd (Finset.mem_univ i0) h)]
    have hle : Finsupp.single ((1 : Fin 2), i0) 1 ≤ e := by
      intro s
      by_cases hs : s = (1, i0)
      · subst hs; rw [Finsupp.single_eq_same, h1]
      · rw [Finsupp.single_apply, if_neg (fun h => hs h.symm)]; exact Nat.zero_le _
    rw [X_def, coeff_monomial_mul, if_pos hle, one_mul]
    set e' := e - Finsupp.single ((1 : Fin 2), i0) 1 with he'
    have hee : e' + Finsupp.single ((1 : Fin 2), i0) 1 = e := tsub_add_cancel_of_le hle
    have hran : (↑e'.support : Set (Fin 2 × κ)) ⊆ Set.range (fun x : κ => ((0 : Fin 2), x)) := by
      rintro ⟨g, i⟩ hs
      have hs' : e' (g, i) ≠ 0 := Finsupp.mem_support_iff.1 hs
      rcases fin_two_eq_zero_or_eq_one g with rfl | rfl
      · exact ⟨i, rfl⟩
      · exfalso
        apply hs'
        rw [he', Finsupp.tsub_apply]
        by_cases hi : i = i0
        · subst hi; rw [Finsupp.single_eq_same, h1]
        · rw [hoth i hi]; simp
    have hmap := Finsupp.mapDomain_comapDomain (fun x : κ => ((0 : Fin 2), x)) iota_inj e' hran
    unfold rho
    rw [← hmap, coeff_subst_rename_inj _ iota_inj]
    show coeff e X.h + -∑ j, (Pi.single i0 (1 : C) : κ → C) j * coeff _ X.h = 0
    rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i0) h), Pi.single_eq_same, one_mul, hmap, hee, add_neg_cancel]
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
