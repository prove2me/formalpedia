-- Prove2me | Theorems.hex_08.hex_5e.Thm_GlobalTheory_CompanionTheory_Tf_Loc_isUnitIntegral_of_conj_mem_unitGL
-- name    : GlobalTheory.CompanionTheory.Tf.Loc.isUnitIntegral_of_conj_mem_unitGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:18:07.639201+00:00
-- url     : https://prove2.me/theorems/085ea6a6-d6bc-4c87-84ef-e9e7ca48ee02
-- title:
--   Loc: is Unit Integral of conj mem unit GL
-- statement:
--   The Loc construction uses the is Unit Integral of conj mem unit GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSecondProperty.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSecondProperty.lean#L8-L28

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_54.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSecondProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Tf GlobalTheory.CompanionTheory.Tf.Loc

theorem GlobalTheory.CompanionTheory.Tf.Loc.isUnitIntegral_of_conj_mem_unitGL {F : Type} [Field F] [ValuativeRel F] {n : ℕ}
    (γ g : GL (Fin n) F) (h : g⁻¹ * γ * g ∈ unitGL (n := Fin n) F) : IsUnitIntegral γ := by sorry
