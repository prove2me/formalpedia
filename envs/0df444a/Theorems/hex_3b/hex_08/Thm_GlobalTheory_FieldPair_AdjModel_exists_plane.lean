-- Prove2me | Theorems.hex_3b.hex_08.Thm_GlobalTheory_FieldPair_AdjModel_exists_plane
-- name    : GlobalTheory.FieldPair.AdjModel.exists_plane
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:23:18.56463+00:00
-- url     : https://prove2.me/theorems/3b0828c9-c962-5645-b345-2742fda3ebb0
-- title:
--   Adj Model: exists plane
-- statement:
--   The Adj Model construction uses the exists plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L132-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L132-L196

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_PairingOfForm_const_mem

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
open MvPolynomial

theorem GlobalTheory.FieldPair.AdjModel.exists_plane (k : Type) [Field k] :
    ∃ (Q : Subring (FractionRing (MvPolynomial (Fin 2) k)))
      (hQ : IsLocModel (algebraMap k _) Q) (x : Fin 2 → Q),
      (∀ i, (x i : FractionRing (MvPolynomial (Fin 2) k)) =
        algebraMap (MvPolynomial (Fin 2) k) _ (X i)) ∧
      Ideal.span {x 0, x 1} = (letI := hQ.isLocalRing; IsLocalRing.maximalIdeal Q) ∧
      ringKrullDim Q = 2 ∧ (∀ i, Prime (x i)) ∧
      IsFreeGen Q (dForm ((algebraMap k _).codRestrict Q hQ.const_mem) x) := by sorry
