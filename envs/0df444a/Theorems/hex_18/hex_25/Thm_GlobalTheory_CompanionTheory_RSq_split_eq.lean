-- Prove2me | Theorems.hex_18.hex_25.Thm_GlobalTheory_CompanionTheory_RSq_split_eq
-- name    : GlobalTheory.CompanionTheory.RSq.split_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:23.791523+00:00
-- url     : https://prove2.me/theorems/182520c3-30cc-532b-810b-3c5545a7fdad
-- title:
--   RSq: split eq
-- statement:
--   The RSq construction uses the split eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L94-L103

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
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical

theorem GlobalTheory.CompanionTheory.RSq.split_eq (h : G2) (hinf : ∀ w, infAt w h = 1) (γ : GL (Fin 2) ℚ) (x : GL (Fin 2) ℝ) :
    realEmb x * h = dia2 γ * (realEmb ((toReal γ)⁻¹ * x) *
      finEmb ℚ 2 ((finiteDiagonal ℚ 2 γ)⁻¹ * (prodEquiv ℚ 2 h).2)) := by sorry
