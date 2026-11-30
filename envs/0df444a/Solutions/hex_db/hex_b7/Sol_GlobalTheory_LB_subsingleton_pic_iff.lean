-- Prove2me | solution 1 for GlobalTheory.LB.subsingleton_pic_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:46:55.233127+00:00
-- url     : https://prove2.me/submissions/9eaea31e-fa0c-4235-87de-3b9dece045a7

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_b0.hex_4c.Thm_GlobalTheory_LB_exists_isGen_iff_free
import Theorems.hex_0e.hex_af.Thm_GlobalTheory_LB_exists_sec_linearEquiv
import Theorems.hex_1d.hex_03.Thm_GlobalTheory_LB_exists_isGen_of_subsingleton_pic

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] {L M : LB (Sp R)}
variable (R)
namespace GlobalTheory.LB
theorem _root_.solution : Subsingleton (CommRing.Pic R) ↔
    ∀ L : LB (Sp R), L.IsLB → ∃ t : LB.Gen L, t.IsGen := by
  refine ⟨fun _ _ => exists_isGen_of_subsingleton_pic, fun h =>
    CommRing.Pic.subsingleton_iff.2 fun N _ _ _ => ?_⟩
  obtain ⟨L, hL, ⟨ψ⟩⟩ := exists_sec_linearEquiv R N
  haveI := (exists_isGen_iff_free hL).1 (h L hL)
  exact .of_equiv ψ
end GlobalTheory.LB
