-- Prove2me | Theorems.hex_02.hex_d1.Thm_P2M_GlobalTheory_MatUnitIdem_comp_prod__b0a6aab62b8e
-- name    : P2M_GlobalTheory_MatUnitIdem_comp_prod__b0a6aab62b8e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:13.733391+00:00
-- url     : https://prove2.me/theorems/02d1455b-285e-5bde-bc7e-9601ce9a290c
-- title:
--   P2 M Global Theory Mat Unit Idem comp prod  b0a6aab62b8e: P2 M Global Theory Mat Unit Idem comp prod  b0a6aab62b8e
-- statement:
--   The P2 M Global Theory Mat Unit Idem comp prod  b0a6aab62b8e construction uses the P2 M Global Theory Mat Unit Idem comp prod  b0a6aab62b8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerOfMatrixUnitsIdempotentSplit.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerOfMatrixUnitsIdempotentSplit.lean#L18-L21

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDirectFactorOfIdempotentStatement
import Definitions.hex_03.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineBundleEighthPowerIsoPowStatement
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerOfMatrixUnitsIdempotentSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.MatUnitIdem
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

theorem P2M_GlobalTheory_MatUnitIdem_comp_prod__b0a6aab62b8e {X Y M : C} [MonObj M] [IsCommMonObj M] {J : Type*} (s : Finset J) (f : X ⟶ Y)
    (g : J → (Y ⟶ M)) : f ≫ ∏ l ∈ s, g l = ∏ l ∈ s, f ≫ g l := by sorry

alias «GlobalTheory».«MatUnitIdem».«comp_prod'» := P2M_GlobalTheory_MatUnitIdem_comp_prod__b0a6aab62b8e
