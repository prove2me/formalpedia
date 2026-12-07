-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker.loc_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:36:42.259718+00:00
-- url     : https://prove2.me/submissions/52257f8c-7773-481e-8c3e-cd3066c4c282

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
theorem _root_.solution (hB : B0) {v : Pl} {x : GL (Fin 2) (Qv v)} {h g : G2}
    (h₁ : IsLoc2 v x h) (hg : finAt v g = 1) : g * h = h * g := by
  refine hB.2.2.2.1 _ _ (fun v' => ?_) (fun w => ?_)
  · rw [Reduction.finAt_mul, Reduction.finAt_mul]
    by_cases e : v' = v
    · subst e
      rw [hg, one_mul, mul_one]
    · rw [h₁.2.1 v' e, one_mul, mul_one]
  · rw [Reduction.infAt_mul, Reduction.infAt_mul, h₁.2.2 w, one_mul, mul_one]
end GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
