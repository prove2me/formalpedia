-- Prove2me | Theorems.hex_40.hex_cb.Thm_GlobalTheory_PicGlue_exists_glue_rigidified
-- name    : GlobalTheory.PicGlue.exists_glue_rigidified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:38:24.545084+00:00
-- url     : https://prove2.me/theorems/40cb265c-815e-54d7-9673-03e2a5cca389
-- title:
--   Pic Glue: exists glue rigidified
-- statement:
--   The Pic Glue construction uses the exists glue rigidified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlueRigidifiedLineBundleClasses.lean#L21-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlueRigidifiedLineBundleClasses.lean#L21-L89

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundlePullOfIsLineBundleOnOpenStatement
import Definitions.hex_4f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleOnOpenPullCompIsoStatement
import Definitions.hex_5d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechLineBundleAmbientOfOpenImmersionStatement
import Definitions.hex_74.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLineBundleIsoOnOpenOfRestrictionIsoStatement
import Definitions.hex_97.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullOfIsLineBundleIsoOnOpenStatement
import Definitions.hex_75.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackGeneratorOfTrivialOnOpenStatement
import Definitions.hex_d7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetractStatement
import Definitions.hex_a0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedLineBundleIsoCocycleIdentityStatement
import Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlueOfOpenCoverCocycleStatement
import Definitions.hex_54.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueRigidifiedLineBundleClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PicGlue

theorem GlobalTheory.PicGlue.exists_glue_rigidified (X Y : Scheme.{0}) (p : X ⟶ Y) (e : Y ⟶ X) (hep : e ≫ p = 𝟙 Y) (hp : FnBij p)
    (Ix : Type) (X' : Ix → Scheme.{0}) (f : ∀ i, X' i ⟶ X) (V : Ix → Y.Opens) (c : ∀ i, Pic (X' i))
    (hf : ∀ i, IsOpenImmersion (f i)) (hr : ∀ i x, x ∈ Set.range (f i) ↔ p x ∈ V i) (hV : ∀ y, ∃ i, y ∈ V i)
    (hrig : ∀ (i : Ix) (T : Scheme.{0}) (t : T ⟶ X' i) (s : T ⟶ Y), t ≫ f i = s ≫ e → GlobalTheory.CechPic.pull t (c i) = 0)
    (hov : ∀ (i k : Ix) (T : Scheme.{0}) (a : T ⟶ X' i) (b : T ⟶ X' k), a ≫ f i = b ≫ f k →
      GlobalTheory.CechPic.pull a (c i) = GlobalTheory.CechPic.pull b (c k)) :
    ∃ c₀ : Pic X, GlobalTheory.CechPic.pull e c₀ = 0 ∧ ∀ i, GlobalTheory.CechPic.pull (f i) c₀ = c i := by sorry
