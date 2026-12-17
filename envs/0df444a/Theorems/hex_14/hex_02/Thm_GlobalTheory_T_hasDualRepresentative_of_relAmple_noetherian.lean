-- Prove2me | Theorems.hex_14.hex_02.Thm_GlobalTheory_T_hasDualRepresentative_of_relAmple_noetherian
-- name    : GlobalTheory.T.hasDualRepresentative_of_relAmple_noetherian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:34:54.208491+00:00
-- url     : https://prove2.me/theorems/14027cfa-9fee-5cc8-a2bf-434cd15a4ea0
-- title:
--   T: has Dual Representative of rel Ample noetherian
-- statement:
--   The T construction uses the has Dual Representative of rel Ample noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDualRepresentativeOfRelAmpleNoetherianStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDualRepresentativeOfRelAmpleNoetherianStatement.lean#L10-L11

import Mathlib
import Definitions.hex_40.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDualRepresentativeOfRelAmpleNoetherian
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_4b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDualRepresentativeOfRelAmpleNoetherianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasDualRepresentative_of_relAmple_noetherian : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L → HasRepAF A g (𝟙_ _) := by sorry
