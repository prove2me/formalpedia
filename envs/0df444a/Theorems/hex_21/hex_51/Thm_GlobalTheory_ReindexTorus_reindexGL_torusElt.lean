-- Prove2me | Theorems.hex_21.hex_51.Thm_GlobalTheory_ReindexTorus_reindexGL_torusElt
-- name    : GlobalTheory.ReindexTorus.reindexGL_torusElt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:58:36.197224+00:00
-- url     : https://prove2.me/theorems/2151a12f-756b-5d87-aa82-a149bc4f115b
-- title:
--   Reindex Torus: reindex GL torus Elt
-- statement:
--   The Reindex Torus construction uses the reindex GL torus Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjUniformizerPowerDiagonalGLReindex.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjUniformizerPowerDiagonalGLReindex.lean#L27-L31

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_0e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjUniformizerPowerDiagonalGLReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ReindexTorus
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem GlobalTheory.ReindexTorus.reindexGL_torusElt (σ : n ≃ n') (ϖ : kˣ) (e : n → ℤ) :
    reindexGL k σ (torusElt k n ϖ e) = torusElt k n' ϖ (e ∘ σ.symm) := by sorry
