-- Prove2me | Theorems.hex_00.hex_bd.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_norm_sub_le_of_near
-- name    : GlobalTheory.CompanionTheory.LTPer.Tilt.norm_sub_le_of_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:10.484376+00:00
-- url     : https://prove2.me/theorems/00bd5639-c987-54b2-813f-e542df390811
-- title:
--   Tilt: norm sub le of near
-- statement:
--   The Tilt construction uses the norm sub le of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSubLeOfNear.lean#L154-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSubLeOfNear.lean#L154-L161

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
variable {l : ℕ} [Fact l.Prime]
variable {ρ : ℝ}

theorem GlobalTheory.CompanionTheory.LTPer.Tilt.norm_sub_le_of_near (hρ : ‖(l : ℂ_[l])‖ ≤ ρ) {x y : Tl l} (h : ‖sh x - sh y‖ ≤ ρ) :
    ‖x - y‖ ≤ ρ := by sorry
