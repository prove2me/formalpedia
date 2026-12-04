-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.detModule_diagUnits_posIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:08:05.516795+00:00
-- url     : https://prove2.me/submissions/394a64c1-0b9b-4be0-8055-03181d3fbd70

import Mathlib
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Theorems.hex_cf.hex_8b.Thm_GroundTheory_Automorphic_Reduction_coe_finset_prod_pos
import Theorems.hex_66.hex_43.Thm_GroundTheory_Automorphic_Reduction_det_diagUnits
import Theorems.hex_9b.hex_81.Thm_GroundTheory_Automorphic_Reduction_ideleModule_posIdele


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) :
    (Reduction.detModule K n (Reduction.diagUnits n fun i =>
      Reduction.posIdele (K := K) (ρ i) (hρ i)) : ℝ) = (∏ i, ρ i) ^ Module.finrank ℚ K := by
  rw [Reduction.detModule, MonoidHom.comp_apply, Reduction.det_diagUnits, map_prod,
    Reduction.coe_finset_prod_pos, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => Reduction.ideleModule_posIdele (ρ i) (hρ i)
end GroundTheory.Automorphic.CuspidalSpectrum
