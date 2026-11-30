-- Prove2me | Theorems.hex_39.hex_a3.Thm_GlobalTheory_OneBasis_Places_val_comap
-- name    : GlobalTheory.OneBasis.Places.val_comap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:06:43.147731+00:00
-- url     : https://prove2.me/theorems/39a3400d-687f-5578-b362-63ca350795b7
-- title:
--   Places: val comap
-- statement:
--   The Places construction uses the val comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsMatrixBasisAllPlacesTorsionDet.lean#L25-L27

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Places

theorem GlobalTheory.OneBasis.Places.val_comap {K F : Type} [Field K] [Field F] (σ : K →+* F) (O : ValuationSubring F) (x : K) :
    (O.comap σ).valuation x = 1 ↔ O.valuation (σ x) = 1 := by sorry
