-- Prove2me | solution 1 for GlobalTheory.IsPsEff.exists_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:51:45.08748+00:00
-- url     : https://prove2.me/submissions/044354da-3e08-46ea-b8af-85c8bb105906

import Mathlib
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_IsAmpleLB_exists_hasNonzeroSec
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_IsPsEff_exists_hasNonzeroSec
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory
variable {X : Scheme.{0}} {H L M N A B : LB X}
variable [IsIntegral X]
namespace GlobalTheory
namespace IsPsEff
theorem _root_.solution [IsLocallyNoetherian X] (hA : IsAmpleLB A) (h : IsPsEff (dual A)) :
    ∃ r : ℕ, 1 ≤ r ∧ HasNonzeroSec (lbZPow A (-r)) := by
  obtain ⟨r, hr, hr'⟩ := h.exists_hasNonzeroSec hA (m := 2) one_le_two
  refine ⟨r, hr, hr'.of_cls_eq (Twist.isLB_lbZPow hA.isLB _)
    (isLB_lbPow (isLB_tens (isLB_lbPow h.1 2) hA.isLB) r) ?_⟩
  rw [cls_lbPow_tens_lbPow h.1 hA.isLB, cls_lbZPow hA.isLB, cls_dual hA.isLB]
  module
end IsPsEff
end GlobalTheory
