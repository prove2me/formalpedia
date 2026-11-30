-- Prove2me | Theorems.hex_0d.hex_3d.Thm_GlobalTheory_T_relIndex_conj_uniformizerPowerDiagonalGL_reindex
-- name    : GlobalTheory.T.relIndex_conj_uniformizerPowerDiagonalGL_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:50:33.700768+00:00
-- url     : https://prove2.me/theorems/0d3d8e2c-7acf-4682-a208-f64426854b4d
-- title:
--   T: rel Index conj uniformizer Power Diagonal GL reindex
-- statement:
--   The T construction uses the rel Index conj uniformizer Power Diagonal GL reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjUniformizerPowerDiagonalGLReindexStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjUniformizerPowerDiagonalGLReindexStatement.lean#L6-L10

import Mathlib
import Definitions.hex_0e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjUniformizerPowerDiagonalGLReindex
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_87.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjUniformizerPowerDiagonalGLReindexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_conj_uniformizerPowerDiagonalGL_reindex : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ϖ : kˣ)
    (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (σ : n ≃ n') (e : n → ℤ),
    ((KO k n').map (MulAut.conj (torusElt k n' ϖ (e ∘ σ.symm))).toMonoidHom).relIndex (KO k n') =
      ((KO k n).map (MulAut.conj (torusElt k n ϖ e)).toMonoidHom).relIndex (KO k n) := by sorry
