-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.unit_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:29:50.217217+00:00
-- url     : https://prove2.me/submissions/0a9e81cf-d95c-44e9-a11b-b7f0265b7ba1

import Definitions.hex_2d.hex_cb.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContDiffOfContDiffOnZeroOff
import Definitions.hex_b1.hex_c4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogInt
import Definitions.hex_ac.hex_84.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenCoord
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_31.hex_2a.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HasCompactSupportCompHypInclAt
import Theorems.hex_d4.hex_5c.Thm_ReciprocityTheory_AnForm_A_log_norm_contDiffOn
import Theorems.hex_c6.hex_fd.Thm_ReciprocityTheory_AnForm_A_hessC_cons
import Theorems.hex_3b.hex_d3.Thm_ReciprocityTheory_AnForm_A_hessC_log_norm
import Theorems.hex_a2.hex_1d.Thm_ReciprocityTheory_AnForm_A_maDens_cons_eq_zero
import Theorems.hex_b9.hex_22.Thm_ReciprocityTheory_AnForm_A_mdisc_cons_zero
import Theorems.hex_76.hex_e1.Thm_ReciprocityTheory_AnForm_A_parts_thm
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution {U : Set (Fin (n + 1) → ℂ)} {v : (Fin (n + 1) → ℂ) → ℝ}
    {φ : Fin n → (Fin (n + 1) → ℂ) → ℝ} (hp : PoincareLelongData U v φ) {u : (Fin (n + 1) → ℂ) → ℂ}
    (hu : DifferentiableOn ℂ u U) (hu0 : ∀ z ∈ U, u z ≠ 0) :
    Integrable (fun z => Real.log ‖u z‖ * densV v φ z) ∧
      ∫ z, Real.log ‖u z‖ * densV v φ z = 0 := by
  obtain ⟨hU, hv, hvc, hvU, hφ⟩ := hp
  have hl := log_norm_contDiffOn hU hu hu0
  have hP := parts_thm n φ v (fun z => Real.log ‖u z‖) U
    ⟨hU, hv.contDiffOn, hvc, hvU, by exact_mod_cast contDiffOn_infty.1 hl 3,
      fun k => by exact_mod_cast contDiffOn_infty.1 (hφ k) 3⟩
  have hsupp : Function.support (fun z => Real.log ‖u z‖ * densV v φ z) ⊆ U := by
    intro z hz
    by_contra hzU
    apply hz
    show Real.log ‖u z‖ * maDens (Fin.cons v φ) z = 0
    rw [maDens_cons_eq_zero φ (fun h => hzU (hvU h)), mul_zero]
  have hzero : ∀ z ∈ U, maDens (Fin.cons (fun z => Real.log ‖u z‖) φ) z = 0 := by
    intro z hz
    unfold maDens
    rw [hessC_cons, hessC_log_norm u z (ReciprocityTheory.AnForm.Osgood.osgood _ U u hU hu z hz) (hu0 z hz),
      mdisc_cons_zero]
    simp
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 hP.2.1, ?_⟩
  have h5 := hP.2.2.2.2
  simp only [maInt] at h5
  have e : ∫ z, Real.log ‖u z‖ * densV v φ z = ∫ z in U, Real.log ‖u z‖ * densV v φ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      Function.notMem_support.1 fun h => hz (hsupp h)).symm
  rw [e]
  show ∫ z in U, Real.log ‖u z‖ * maDens (Fin.cons v φ) z = 0
  rw [h5]
  exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by rw [hzero z hz, mul_zero]
end ReciprocityTheory.AnForm.A
