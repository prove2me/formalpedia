-- Prove2me | Theorems.hex_0d.hex_f4.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_Ident_exists_diag_unitary
-- name    : GlobalTheory.CompanionTheory.RealCount.Tope.Ident.exists_diag_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:04:55.331059+00:00
-- url     : https://prove2.me/theorems/0df475b4-840a-556d-b270-592ccbe3c557
-- title:
--   Ident: exists diag unitary
-- statement:
--   The Ident construction uses the exists diag unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L190-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L190-L204

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope GlobalTheory.CompanionTheory.RealCount.Tope.Ident
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.Tope.Ident.exists_diag_unitary (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ = 1) :
    ∃ k : Matrix.unitaryGroup (Fin n) ℂ, k.1 = diagonal z ∧
      (k⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = diagonal (fun a => conj (z a)) := by sorry
