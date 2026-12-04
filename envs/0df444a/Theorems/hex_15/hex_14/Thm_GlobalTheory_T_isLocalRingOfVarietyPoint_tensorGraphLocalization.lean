-- Prove2me | Theorems.hex_15.hex_14.Thm_GlobalTheory_T_isLocalRingOfVarietyPoint_tensorGraphLocalization
-- name    : GlobalTheory.T.isLocalRingOfVarietyPoint_tensorGraphLocalization
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:28:11.334286+00:00
-- url     : https://prove2.me/theorems/15144cad-af47-5392-9f6d-865d17cb69db
-- title:
--   T: is Local Ring Of Variety Point tensor Graph Localization
-- statement:
--   The T construction uses the is Local Ring Of Variety Point tensor Graph Localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalRingOfVarietyPointTensorGraphLocalizationStatement.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalRingOfVarietyPointTensorGraphLocalizationStatement.lean#L13-L18

import Mathlib
import Definitions.hex_24.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingOfVarietyPointTensorGraphLocalization
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
import Definitions.hex_be.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingOfVarietyPointTensorGraphLocalizationStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLocalRingOfVarietyPoint_tensorGraphLocalization : ∀ {K κ' L : Type} [Field K] [Field κ'] [Field L] [Algebra ℂ K] [Algebra ℂ κ']
  [Algebra ℂ L] [Algebra (K ⊗[ℂ] κ') L] [IsScalarTower ℂ (K ⊗[ℂ] κ') L]
  [IsFractionRing (K ⊗[ℂ] κ') L] (σ : K →ₐ[ℂ] κ'),
  Algebra.EssFiniteType ℂ K → Algebra.EssFiniteType ℂ κ' →
  IsLocModel (algebraMap ℂ L) (GlobalTheory.DiagLoc.loc L σ) := by sorry
