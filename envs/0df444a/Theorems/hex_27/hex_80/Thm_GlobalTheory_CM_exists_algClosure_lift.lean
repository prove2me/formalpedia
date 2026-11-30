-- Prove2me | Theorems.hex_27.hex_80.Thm_GlobalTheory_CM_exists_algClosure_lift
-- name    : GlobalTheory.CM.exists_algClosure_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:35:25.468964+00:00
-- url     : https://prove2.me/theorems/2780ed5c-e75a-5fe8-af43-de10fb025c44
-- title:
--   CM: exists alg Closure lift
-- statement:
--   The CM construction uses the exists alg Closure lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TateIsoExistsAlgClosed.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TateIsoExistsAlgClosed.lean#L12-L16

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_45.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnitOfPowEqOne
import Definitions.hex_13.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionFieldExtStatement
import Definitions.hex_7c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TateIsoExistsAlgClosed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM

theorem GlobalTheory.CM.exists_algClosure_lift {K k : Type} [Field K] [Field k] [IsAlgClosed k] (β : K →+* k) :
    ∃ j : AlgebraicClosure K →+* k, j.comp (algebraMap K (AlgebraicClosure K)) = β := by sorry
