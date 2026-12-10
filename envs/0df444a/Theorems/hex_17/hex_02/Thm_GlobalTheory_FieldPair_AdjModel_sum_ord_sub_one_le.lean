-- Prove2me | Theorems.hex_17.hex_02.Thm_GlobalTheory_FieldPair_AdjModel_sum_ord_sub_one_le
-- name    : GlobalTheory.FieldPair.AdjModel.sum_ord_sub_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:13:25.388479+00:00
-- url     : https://prove2.me/theorems/1702834c-b85d-5de8-8c9a-04ec82f6c84a
-- title:
--   Adj Model: sum ord sub one le
-- statement:
--   The Adj Model construction uses the sum ord sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L198-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L198-L244

import Mathlib
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_7b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdDFormNonneg
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFreeGenOfFormallyEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.TopForm
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.AdjModel
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}

theorem GlobalTheory.FieldPair.AdjModel.sum_ord_sub_one_le [PerfectField k] {x : Fin n → K} (hx : TrBasis c x)
    (h0 : dForm c x ≠ 0) (hx0 : ∀ i, x i ≠ 0) (E : Place c) :
    ∑ i, E.ord (x i) - 1 ≤ E.formOrd (dForm c x) := by sorry
