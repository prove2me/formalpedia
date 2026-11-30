-- Prove2me | Theorems.hex_17.hex_2d.Thm_GlobalTheory_CompanionTheory_SmGL_Bernstein_proportional_of_equiv
-- name    : GlobalTheory.CompanionTheory.SmGL.Bernstein.proportional_of_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:06.954412+00:00
-- url     : https://prove2.me/theorems/172d7250-a86a-5e9a-bcaa-254a10f3247a
-- title:
--   Bernstein: proportional of equiv
-- statement:
--   The Bernstein construction uses the proportional of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetInducedTwoCharacters.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetInducedTwoCharacters.lean#L12-L28

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_2d.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationUniqueSubquotientStatement
import Definitions.hex_b5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiagStatement
import Definitions.hex_64.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorScalarDiagonalStatement
import Definitions.hex_00.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetInducedTwoCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmGL GlobalTheory.CompanionTheory.SmGL.Bernstein

theorem GlobalTheory.CompanionTheory.SmGL.Bernstein.proportional_of_equiv {G V V' W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G V} {τ' : Representation ℂ G V'} {σ : Representation ℂ G W}
    (E : τ.Equiv τ')
    (h : ∀ φ ψ : τ'.IntertwiningMap σ, φ.toLinearMap = 0 ∨ ∃ c : ℂ, ψ.toLinearMap = c • φ.toLinearMap)
    (φ ψ : τ.IntertwiningMap σ) :
    φ.toLinearMap = 0 ∨ ∃ c : ℂ, ψ.toLinearMap = c • φ.toLinearMap := by sorry
