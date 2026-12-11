-- Prove2me | Theorems.hex_13.hex_78.Thm_GlobalTheory_FieldPair_AdjModel_eq_of_centre
-- name    : GlobalTheory.FieldPair.AdjModel.eq_of_centre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:20:11.071637+00:00
-- url     : https://prove2.me/theorems/13787e25-491b-55e0-9da9-d7b1c0fbcf2e
-- title:
--   Adj Model: eq of centre
-- statement:
--   The Adj Model construction uses the eq of centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L280-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L280-L328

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

theorem GlobalTheory.FieldPair.AdjModel.eq_of_centre {Q : Subring K} (hQ : IsLocModel c Q) {t u : Q} {S E : Place c}
    (hu : ¬ IsUnit u) (hu0 : (u : K) ≠ 0) (hd : ringKrullDim Q = 2) (hp : Prime t)
    (hS : S.IsPrimeOf Q) (ht : S.ord (t : K) = 1) (hE : E.Contains Q)
    (h1 : E.ord (t : K) ≠ 0) (h2 : E.ord (u : K) = 0) : E = S := by sorry
