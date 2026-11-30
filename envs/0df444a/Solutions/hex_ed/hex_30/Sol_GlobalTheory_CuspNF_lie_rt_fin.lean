-- Prove2me | solution 1 for GlobalTheory.CuspNF.lie_rt_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:00:31.182432+00:00
-- url     : https://prove2.me/submissions/51e555ce-0bc4-489f-a625-03659d926c4c

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep
open scoped ContDiff Classical
open GlobalTheory GlobalTheory.CuspNF
variable (E : Type) [Field E] [NumberField E]
variable {E} {a : ℕ}
namespace GlobalTheory.CuspNF
theorem _root_.solution (X : Lie E a) (k : GL (Fin a) (Af E)) :
    lie E a X * rt E a (finGL E a k) = rt E a (finGL E a k) * lie E a X :=
  LinearMap.ext fun φ => Subtype.ext <| funext fun g =>
    congrArg (fun f => fderiv ℝ f (oneL E a) X) (chart_rt_fin φ.1 g k)
end GlobalTheory.CuspNF
