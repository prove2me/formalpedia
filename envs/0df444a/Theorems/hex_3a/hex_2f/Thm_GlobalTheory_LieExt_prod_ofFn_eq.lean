-- Prove2me | Theorems.hex_3a.hex_2f.Thm_GlobalTheory_LieExt_prod_ofFn_eq
-- name    : GlobalTheory.LieExt.prod_ofFn_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:28:27.893144+00:00
-- url     : https://prove2.me/theorems/3a2f95ad-1ba2-5bc0-a221-0836d0c317c6
-- title:
--   Lie Ext: prod of Fn eq
-- statement:
--   The Lie Ext construction uses the prod of Fn eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionExtendsAbelianSchemeDvr.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionExtendsAbelianSchemeDvr.lean#L21-L26

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentCoordsBaseChangeSmoothCommGroupStatement
import Definitions.hex_36.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankCommonEigenspaceCoordsStatement
import Definitions.hex_41.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartSplitsByIdempotentMatricesDomainStatement
import Definitions.hex_f2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankIdempotentMatrixLocalRingMapFieldStatement
import Definitions.hex_ba.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionExtendsAbelianSchemeDvr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.LieExt

theorem GlobalTheory.LieExt.prod_ofFn_eq {X : Type*} [Monoid X] {V : Type*} [AddCommMonoid V] (T : V → X)
    (h0 : T 0 = 1) (hadd : ∀ c c', T (c + c') = T c * T c') :
    ∀ {a : ℕ} (w : Fin a → V), (List.ofFn (fun i => T (w i))).prod = T (∑ i, w i)
  := by sorry
