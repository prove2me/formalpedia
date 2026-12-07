-- Prove2me | Theorems.hex_0d.hex_67.Thm_GlobalTheory_CompanionTheory_RSq_mem_level
-- name    : GlobalTheory.CompanionTheory.RSq.mem_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:14.076689+00:00
-- url     : https://prove2.me/theorems/0d671cee-ac63-47da-bdef-af5ee417b443
-- title:
--   RSq: mem level
-- statement:
--   The RSq construction uses the mem level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L131-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L131-L153

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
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

theorem GlobalTheory.CompanionTheory.RSq.mem_level {N : ℕ} [NeZero N] {v : Pl} {γ : GL (Fin 2) ℚ} {h : G2}
    (hh : IsLoc2 v (Matrix.GeneralLinearGroup.map (algebraMap ℚ (Qv v)) γ) h)
    (hint : ∀ v' ≠ v, Matrix.GeneralLinearGroup.map (algebraMap ℚ (Qv v')) γ⁻¹ ∈ integralGL (Qv v') 2)
    (h10 : (γ⁻¹ : GL (Fin 2) ℚ) 1 0 = 0) : uOf γ h ∈ Gamma0Level N := by sorry
