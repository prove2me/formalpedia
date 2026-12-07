-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSq.glAt_u_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:37:00.739825+00:00
-- url     : https://prove2.me/submissions/141a2c22-ba02-4be5-978f-aa2218abd16f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
import Theorems.hex_43.hex_59.Thm_GlobalTheory_CompanionTheory_RSq_glAt_snd
import Theorems.hex_e8.hex_79.Thm_GlobalTheory_CompanionTheory_RSq_glAt_diag
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical
namespace GlobalTheory.CompanionTheory.RSq
theorem _root_.solution {v : Pl} {γ : GL (Fin 2) ℚ} {h : G2}
    (hh : IsLoc2 v (Matrix.GeneralLinearGroup.map (algebraMap ℚ (Qv v)) γ) h) : glAt v (uOf γ h) = 1 := by
  rw [uOf, map_mul, map_inv, glAt_snd, glAt_diag, hh.1, inv_mul_cancel]
end GlobalTheory.CompanionTheory.RSq
