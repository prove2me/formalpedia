-- Prove2me | Theorems.hex_39.hex_03.Thm_GlobalTheory_Mum_injective_gp_app
-- name    : GlobalTheory.Mum.injective_gp_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:18:03.818622+00:00
-- url     : https://prove2.me/theorems/3903016e-8a46-5f0a-b475-8f72d97b0f4d
-- title:
--   Mum: injective gp app
-- statement:
--   The Mum construction uses the injective gp app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericChartFunctionsFractionsSmooth.lean#L13-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericChartFunctionsFractionsSmooth.lean#L13-L45

import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_8e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementAffineSectionGenerated
import Definitions.hex_a8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericChartFunctionsFractionsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.injective_gp_app {R : Type} [CommRing R] [IsDomain R] (M : Modif R) (U : M.S.Opens) :
    Function.Injective (M.gp.app U).hom := by sorry
