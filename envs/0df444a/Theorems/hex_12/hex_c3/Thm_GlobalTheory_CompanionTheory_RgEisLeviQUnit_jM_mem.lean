-- Prove2me | Theorems.hex_12.hex_c3.Thm_GlobalTheory_CompanionTheory_RgEisLeviQUnit_jM_mem
-- name    : GlobalTheory.CompanionTheory.RgEisLeviQUnit.jM_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T11:59:23.479152+00:00
-- url     : https://prove2.me/theorems/12c367c5-2fc0-4933-afb4-90dbb3bdebbc
-- title:
--   Rg Eis Levi QUnit: j M mem
-- statement:
--   The Rg Eis Levi QUnit construction uses the j M mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviQuotientOfBlockDet.lean#L504-L520
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviQuotientOfBlockDet.lean#L504-L520

import Mathlib
import Definitions.hex_e3.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_ConvGrOf
import Definitions.hex_94.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviQuotientOfBlockDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLeviQUnit
open PositivityTheory.RgEis
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.RgEisLeviQUnit.jM_mem {ι : Type} [Fintype ι] [DecidableEq ι] {s : Set ι} [Fintype ↥sᶜ] [DecidableEq ↥sᶜ] (O : Subring R)
    (m : Matrix (↥sᶜ ⊕ ↥sᶜ) (↥sᶜ ⊕ ↥sᶜ) R) (h : ∀ x y, m x y ∈ O) (r c : ι ⊕ ι) : jM (emb s) m r c ∈ O := by sorry
