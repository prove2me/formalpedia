-- Prove2me | Theorems.hex_44.hex_17.Thm_GlobalTheory_FieldPair_residuePlace_of_locModel
-- name    : GlobalTheory.FieldPair.residuePlace_of_locModel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:16.268807+00:00
-- url     : https://prove2.me/theorems/4417d1df-b0c4-5b38-8bbe-eda8b9c469e5
-- title:
--   Field Pair: residue Place of loc Model
-- statement:
--   The Field Pair construction uses the residue Place of loc Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResiduePlaceOfTwoDimLocalModel.lean#L15-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResiduePlaceOfTwoDimLocalModel.lean#L15-L145

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_4f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResiduePlaceOfTwoDimLocalModel
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair

theorem GlobalTheory.FieldPair.residuePlace_of_locModel : ∀ {L K : Type} [Field L] [Field K] (cL : ℂ →+* L) (cK : ℂ →+* K) (Q : Subring L) (hQ : IsLocModel cL Q) (t u : Q),
  Ideal.span {t, u} = (letI := hQ.isLocalRing; IsLocalRing.maximalIdeal Q) → ringKrullDim Q = 2 →
  ∀ (S : Place cL) (ψ : S.ring →+* K), S.IsPrimeOf Q → S.ord (t : L) = 1 →
  Function.Surjective ψ → (∀ a, ψ (S.const a) = cK a) →
  ∃ F : Place cK, (∀ a : K, a ∈ F.ring ↔ ∃ q : S.ring, (q : L) ∈ Q ∧ ψ q = a) ∧
    ∀ us : S.ring, (us : L) = u → F.ord (ψ us) = 1 := by sorry
