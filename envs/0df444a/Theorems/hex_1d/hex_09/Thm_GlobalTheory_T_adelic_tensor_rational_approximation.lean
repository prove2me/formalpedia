-- Prove2me | Theorems.hex_1d.hex_09.Thm_GlobalTheory_T_adelic_tensor_rational_approximation
-- name    : GlobalTheory.T.adelic_tensor_rational_approximation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:53.809761+00:00
-- url     : https://prove2.me/theorems/1d099554-8646-5481-92f6-5f63b2e5ae86
-- title:
--   T: adelic tensor rational approximation
-- statement:
--   The T construction uses the adelic tensor rational approximation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicTensorRationalApproximationStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicTensorRationalApproximationStatement.lean#L9-L10

import Mathlib
import Definitions.hex_36.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicTensorRationalApproximation
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_76.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicTensorRationalApproximationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelic_tensor_rational_approximation : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ε : ℝ), 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ b : AF F ⊗[F] E, ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ ∃ c : E, (q : AF F ⊗[F] E) * b - inclR (F := F) (AF F) c ∈ boxE F E ε := by sorry
