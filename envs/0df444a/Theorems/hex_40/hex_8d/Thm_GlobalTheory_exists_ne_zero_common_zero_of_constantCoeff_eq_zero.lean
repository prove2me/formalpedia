-- Prove2me | Theorems.hex_40.hex_8d.Thm_GlobalTheory_exists_ne_zero_common_zero_of_constantCoeff_eq_zero
-- name    : GlobalTheory.exists_ne_zero_common_zero_of_constantCoeff_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:50:47.231908+00:00
-- url     : https://prove2.me/theorems/408d0152-76dc-4224-af6e-38cc173558ef
-- title:
--   Global Theory: exists ne zero common zero of constant Coeff eq zero
-- statement:
--   The Global Theory construction uses the exists ne zero common zero of constant Coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNeZeroCommonZeroOfConstantCoeffEqZero.lean#L7-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNeZeroCommonZeroOfConstantCoeffEqZero.lean#L7-L53

import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_f1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroCommonZeroOfConstantCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.exists_ne_zero_common_zero_of_constantCoeff_eq_zero :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n r : ℕ) (f : Fin r → MvPolynomial (Fin n) k),
      (∀ i, MvPolynomial.constantCoeff (f i) = 0) → r < n →
        ∃ x : Fin n → k, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 := by sorry
