-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.isLoc2_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:09.768704+00:00
-- url     : https://prove2.me/submissions/e7ccee61-1129-4eb6-a66b-ea667a63bd6f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
namespace GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
theorem _root_.solution {v : Pl} {x : GL (Fin 2) (Qv v)} {h h' : G2}
    (hext : ∀ g g' : G2, (∀ v, finAt v g = finAt v g') → (∀ w, infAt w g = infAt w g') → g = g')
    (hx : IsLoc2 v x h) (hy : IsLoc2 v x h') : h = h' := by
  refine hext _ _ (fun v' => ?_) (fun w => by rw [hx.2.2 w, hy.2.2 w])
  by_cases e : v' = v
  · subst e; rw [hx.1, hy.1]
  · rw [hx.2.1 v' e, hy.2.1 v' e]
end GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
