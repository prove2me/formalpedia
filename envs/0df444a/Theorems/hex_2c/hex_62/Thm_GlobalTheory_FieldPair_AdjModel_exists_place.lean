-- Prove2me | Theorems.hex_2c.hex_62.Thm_GlobalTheory_FieldPair_AdjModel_exists_place
-- name    : GlobalTheory.FieldPair.AdjModel.exists_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:21:23.660258+00:00
-- url     : https://prove2.me/theorems/2c62792a-c75d-56b9-a686-f2506014326c
-- title:
--   Adj Model: exists place
-- statement:
--   The Adj Model construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L62-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L62-L128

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
import Theorems.hex_87.hex_92.Thm_GlobalTheory_TransferCompare_exists_place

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

theorem GlobalTheory.FieldPair.AdjModel.exists_place {Q : Subring K} (hQ : IsLocModel c Q) {t : Q} (ht : Prime t) :
    ∃ S : Place c, S.IsPrimeOf Q ∧ S.ord (t : K) = 1 ∧
      ∀ P : Place c, P.IsPrimeOf Q → P.ring ≠ S.ring → P.ord (t : K) = 0 := by sorry
