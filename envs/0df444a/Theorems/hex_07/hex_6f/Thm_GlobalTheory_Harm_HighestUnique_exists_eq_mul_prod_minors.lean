-- Prove2me | Theorems.hex_07.hex_6f.Thm_GlobalTheory_Harm_HighestUnique_exists_eq_mul_prod_minors
-- name    : GlobalTheory.Harm.HighestUnique.exists_eq_mul_prod_minors
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:45:32.873155+00:00
-- url     : https://prove2.me/theorems/076f37bc-c027-5b59-9dd0-441884054025
-- title:
--   Highest Unique: exists eq mul prod minors
-- statement:
--   The Highest Unique construction uses the exists eq mul prod minors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsEqMulProdMinors.lean#L250-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsEqMulProdMinors.lean#L250-L279

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
variable [CharZero K] {p q n : ℕ}

theorem GlobalTheory.Harm.HighestUnique.exists_eq_mul_prod_minors [DecidableEq σ] (z : Fin p × Fin n → σ)
    (hz : Function.Injective z) (e : Fin p → Fin n) (he : Function.Injective e)
    {P : MvPolynomial σ K} (c : Fin p → ℕ)
    (hrow : ∀ i, ∀ m ∈ P.support, ∑ k, m (z (i, k)) = partOf c i)
    (hinv : ∀ i j : Fin p, i < j → ∀ t : K,
      bind₁ (fun s => X s + ∑ k, if s = z (j, k) then C t * X (z (i, k)) else 0) P = P)
    (hv : ∀ i k, k ∉ Set.range e → z (i, k) ∉ P.vars)
    (hcol : ∀ k l, k < l → colOp K z (e k) (e l) P = 0) :
    ∃ Q : MvPolynomial σ K, (∀ w : Fin p × Fin p, z (w.1, e w.2) ∉ Q.vars) ∧
      P = Q * ∏ i : Fin p, (Matrix.of fun a b : Fin (i.val + 1) =>
        (X (z (lead i a, e (lead i b))) : MvPolynomial σ K)).det ^ c i := by sorry
