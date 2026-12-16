-- Prove2me | Theorems.hex_36.hex_1a.Thm_GlobalTheory_T_measurable_fibre_count_over
-- name    : GlobalTheory.T.measurable_fibre_count_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:41:22.420544+00:00
-- url     : https://prove2.me/theorems/361a8a12-8972-5b81-8bbc-51edafca8075
-- title:
--   T: measurable fibre count over
-- statement:
--   The T construction uses the measurable fibre count over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOverStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOverStatement.lean#L9-L11

import Mathlib
import Definitions.hex_12.hex_73.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOver
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.measurable_fibre_count_over : ∀ (n m : ℕ) (S : Set (EuclideanSpace ℂ (Fin n))), IsSigmaCompact S →
  Measurable (fun p : (Fin m → Fin n → ℂ) × EuclideanSpace ℂ (Fin m) => cntOver S p.1 p.2) := by sorry
