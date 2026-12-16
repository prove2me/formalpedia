-- Prove2me | Theorems.hex_46.hex_14.Thm_GlobalTheory_T_ae_polynomial_nonvanishing_rows
-- name    : GlobalTheory.T.ae_polynomial_nonvanishing_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:46:03.239962+00:00
-- url     : https://prove2.me/theorems/4614c5fc-fdcb-546b-8a41-3432f5561590
-- title:
--   T: ae polynomial nonvanishing rows
-- statement:
--   The T construction uses the ae polynomial nonvanishing rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AePolynomialNonvanishingRowsStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AePolynomialNonvanishingRowsStatement.lean#L9-L11

import Mathlib
import Definitions.hex_dd.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AePolynomialNonvanishingRows
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_17.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AePolynomialNonvanishingRowsStatement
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

theorem GlobalTheory.T.ae_polynomial_nonvanishing_rows : ∀ (n e δ : ℕ) (h : HermNorm n) (q : MvPolynomial (Fin e × Fin n) ℂ), q ≠ 0 → IsMultiHomog δ q →
  ∀ᵐ π : Fin (e + 1) → Fin n → ℂ, eval (nrmGroups h e (coefRows h π)) q ≠ 0 := by sorry
