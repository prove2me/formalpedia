-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.Dt_dia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:29.675915+00:00
-- url     : https://prove2.me/submissions/52775897-b482-4476-b889-3cda0c97e443

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Theorems.hex_f3.hex_90.Thm_GlobalTheory_CompanionTheory_RSZeta_det_dia
import Theorems.hex_25.hex_4a.Thm_GlobalTheory_CompanionTheory_RSZeta_Dt_mul
import Theorems.hex_b7.hex_3c.Thm_GlobalTheory_CompanionTheory_RSZeta_md_pri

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution (γ : GL (Fin 2) ℚ) (g : G2) : Dt (dia2 γ * g) = Dt g := by
  rw [Dt_mul, Dt, det_dia, md_pri, one_mul]
end GlobalTheory.CompanionTheory.RSZeta
