-- Prove2me | solution 1 for GlobalTheory.LB.isFrame_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:40.757666+00:00
-- url     : https://prove2.me/submissions/3273152a-030d-4168-837d-379e8ea50ea1

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_bijective_smul_of_isBaseChange
import Theorems.hex_1c.hex_8b.Thm_GlobalTheory_QCoh_isBaseChange_germLinear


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
variable {F : X.Modules} {U : X.Opens} {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution [F.IsQuasicoherent] (hU : IsAffineOpen U) {e : Γ(F, U)}
    (he : Function.Bijective fun a : Γ(X, U) => a • e) : IsFrame e :=
  have H (x : U) := bijective_smul_of_isBaseChange (QCoh.isBaseChange_germLinear F hU x) he
  fun _ h => Descent.bijective_smul_of_stalk (fun x hx => H ⟨x, hx⟩) h
end GlobalTheory.LB
