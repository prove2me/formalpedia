-- Prove2me | Theorems.hex_16.hex_9b.Thm_GlobalTheory_CompanionTheory_Hilb_isWtOn_transfer
-- name    : GlobalTheory.CompanionTheory.Hilb.isWtOn_transfer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:45:02.392407+00:00
-- url     : https://prove2.me/theorems/169bdfd9-16ae-5434-9753-3631fffdce1d
-- title:
--   Hilb: is Wt On transfer
-- statement:
--   The Hilb construction uses the is Wt On transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterFormulaOfDiscreteSeriesDatum.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterFormulaOfDiscreteSeriesDatum.lean#L67-L80

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hilb
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgDs.Hilb
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}

theorem GlobalTheory.CompanionTheory.Hilb.isWtOn_transfer {A C : T.V →ₗ[ℂ] L2 ε}
    (hA : ∀ (k : S7.KG ε) (v : T.V), A (T.op k v) = rreg ε (S7.toMK k) (A v))
    (hC : ∀ (k : S7.KG ε) (v : T.V), C (T.op k v) = rreg ε (S7.toMK k) (C v))
    (hinj : Function.Injective A) {μ : Fin n → ℝ} {u : T.V}
    (h : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) μ (A u)) :
    Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (rreg ε) μ (C u) := by sorry
