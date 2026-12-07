-- Prove2me | Theorems.hex_23.hex_9e.Thm_GlobalTheory_CompanionTheory_RSq_up_facts
-- name    : GlobalTheory.CompanionTheory.RSq.up_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:33.246626+00:00
-- url     : https://prove2.me/theorems/239e2e56-3de2-5df7-b8da-2cab72a24c07
-- title:
--   RSq: up facts
-- statement:
--   The RSq construction uses the up facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L342-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L342-L355

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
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
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical UpperHalfPlane

theorem GlobalTheory.CompanionTheory.RSq.up_facts {p : ℕ} {P : ℚˣ} (hP : (P : ℚ) = p) (b : ℕ) :
    ((toReal (uni2 (b : ℚ) * dg2 P 1))⁻¹ : GL (Fin 2) ℝ).det.val = (p : ℝ)⁻¹ ∧
    (((toReal (uni2 (b : ℚ) * dg2 P 1))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
    (((toReal (uni2 (b : ℚ) * dg2 P 1))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 ∧
    (((toReal (uni2 (b : ℚ) * dg2 P 1))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (p : ℝ)⁻¹ ∧
    (((toReal (uni2 (b : ℚ) * dg2 P 1))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(b : ℝ) * (p : ℝ)⁻¹ := by sorry
