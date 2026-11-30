-- Prove2me | Theorems.hex_3c.hex_1a.Thm_GlobalTheory_Specialise_specializes_iff_over
-- name    : GlobalTheory.Specialise.specializes_iff_over
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:13:25.450572+00:00
-- url     : https://prove2.me/theorems/3c1a39d5-a6d8-55c7-9c6b-9e1fe3410b95
-- title:
--   Specialise: specializes iff over
-- statement:
--   The Specialise construction uses the specializes iff over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueSpecializes.lean#L497-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueSpecializes.lean#L497-L505

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
open MonObj
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {S : Scheme.{0}} {A : Over S}
  {hi : Function.Injective i} {ev : R →+* C} {b : Sp R ⟶ S} {sK : Sp K ⟶ S} {sC : Sp C ⟶ S}

theorem GlobalTheory.Specialise.specializes_iff_over (hK : spMap i ≫ b = sK) (hC : spMap ev ≫ b = sC) (x : Over.mk sK ⟶ A)
    (y : Over.mk sC ⟶ A) : Specializes hi ev A.hom b x.left y.left ↔
      ∃ ξ : Over.mk (spMap (algebraMap R (LocAt ev)) ≫ b) ⟶ A,
        (Over.homMk (spMap (LocAt.emb hi ev)) ((spMap_spMap (LocAt.emb_algebraMap hi ev) b).trans hK) :
          Over.mk sK ⟶ Over.mk (spMap (algebraMap R (LocAt ev)) ≫ b)) ≫ ξ = x ∧
        (Over.homMk (spMap (LocAt.eval ev)) ((spMap_spMap (LocAt.eval_algebraMap ev) b).trans hC) :
          Over.mk sC ⟶ Over.mk (spMap (algebraMap R (LocAt ev)) ≫ b)) ≫ ξ = y := by sorry
