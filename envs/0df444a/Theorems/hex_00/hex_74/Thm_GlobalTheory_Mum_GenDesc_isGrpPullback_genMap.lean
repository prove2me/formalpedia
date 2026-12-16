-- Prove2me | Theorems.hex_00.hex_74.Thm_GlobalTheory_Mum_GenDesc_isGrpPullback_genMap
-- name    : GlobalTheory.Mum.GenDesc.isGrpPullback_genMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:55:49.455313+00:00
-- url     : https://prove2.me/theorems/007429bd-3eb3-5b30-bd72-b96a61923f27
-- title:
--   Gen Desc: is Grp Pullback gen Map
-- statement:
--   The Gen Desc construction uses the is Grp Pullback gen Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackGenericFibreFractionFieldMap.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackGenericFibreFractionFieldMap.lean#L11-L16

import Mathlib
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_91.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenericFibreFractionFieldMap
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.GenDesc

theorem GlobalTheory.Mum.GenDesc.isGrpPullback_genMap : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R') (hρ : Function.Injective ρ) (G' : Over (Sp R')) [GrpObj G'] (G : Over (Sp R)) [GrpObj G] (β : G'.left ⟶ G.left) (h : IsGrpPullback G' G (spMap ρ) β), IsGrpPullback ((Over.pullback (jK R')).obj G') ((Over.pullback (jK R)).obj G) (spMap (fracMap ρ hρ)) (genMap hρ β h.1.w) := by sorry
