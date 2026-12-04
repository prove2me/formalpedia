-- Prove2me | Theorems.hex_0e.hex_67.Thm_GlobalTheory_T_isLocalRingOfVarietyPoint_localization_placeTensor
-- name    : GlobalTheory.T.isLocalRingOfVarietyPoint_localization_placeTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:06:24.208039+00:00
-- url     : https://prove2.me/theorems/0e67e7e7-f466-594f-a0a0-64533b8537ec
-- title:
--   T: is Local Ring Of Variety Point localization place Tensor
-- statement:
--   The T construction uses the is Local Ring Of Variety Point localization place Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalRingOfVarietyPointLocalizationPlaceTensorStatement.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalRingOfVarietyPointLocalizationPlaceTensorStatement.lean#L13-L18

import Mathlib
import Definitions.hex_34.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingOfVarietyPointLocalizationPlaceTensor
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_45.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingOfVarietyPointLocalizationPlaceTensorStatement
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens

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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLocalRingOfVarietyPoint_localization_placeTensor : ∀ {K κ' L : Type} [Field K] [Field κ'] [Field L] [Algebra ℂ K] [Algebra ℂ κ'] [Algebra ℂ L]
    [Algebra (K ⊗[ℂ] κ') L] [IsScalarTower ℂ (K ⊗[ℂ] κ') L] [IsFractionRing (K ⊗[ℂ] κ') L]
    (E : Place (algebraMap ℂ K)) (𝔭 : Ideal (tens (κ' := κ') (placeAlg E))) [𝔭.IsPrime],
  (∃ O' : Subring κ', IsLocModel (algebraMap ℂ κ') O') →
  IsLocModel (algebraMap ℂ L) (locAt (L := L) 𝔭) := by sorry
