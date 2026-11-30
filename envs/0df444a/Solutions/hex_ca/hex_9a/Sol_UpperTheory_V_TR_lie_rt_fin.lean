-- Prove2me | solution 1 for UpperTheory.V.TR.lie_rt_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:36:02.93804+00:00
-- url     : https://prove2.me/submissions/124e2fc4-8eab-43af-b5d9-441ab50f3931

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyReal E]
variable {E} {a : ℕ}
namespace UpperTheory.V.TR
theorem _root_.solution (X : Lie E a) (k : GL (Fin a) (Af E)) :
    lie E a X * rt E a (finGL E a k) = rt E a (finGL E a k) * lie E a X :=
  LinearMap.ext fun φ => Subtype.ext <| funext fun g =>
    congrArg (fun f => fderiv ℝ f (oneL E a) X) (chart_rt_fin φ.1 g k)
end UpperTheory.V.TR
