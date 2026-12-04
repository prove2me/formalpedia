-- Prove2me | solution 1 for GlobalTheory.MatchCoord.isFrameAt_genCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:52.684267+00:00
-- url     : https://prove2.me/submissions/fd0ddc1c-7beb-41d3-973d-365442109661

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_d6.hex_d1.Thm_GlobalTheory_MatchCoord_stk_valF_g
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
variable {L : LB X} {L' : LB X'}
namespace GlobalTheory.MatchCoord
theorem _root_.solution {y : Sp F ⟶ X} {τ : LB.Gen (L.pull y)} (hτ : τ.IsGen) : IsFrameAt L y (genCoord τ) := by
  have val : ∀ a, ⊤ ≤ y ⁻¹ᵁ L.U a → toStk (pt F) (genCoord τ a) = (gm (𝟙 _) (pt F) _ (τ.s fun _ => a)).val :=
    fun a ha => toStk_valF _ _ _ (mem_pull.2 (mem_of_le ha)) _
  refine ⟨fun a ha e => ?_, fun a b ha hb => (toStk (pt F)).injective ?_⟩
  · have := val a ha
    rw [e, map_zero] at this
    exact Units.ne_zero _ this.symm
  · rw [map_mul, val a ha, val b hb, stk_valF_g ha hb, ← Units.val_mul]
    refine congrArg Units.val ((gen_trans hτ (𝟙 _) (pt F) (mem_pull.2 (mem_of_le ha))
      (mem_pull.2 (mem_of_le hb))).trans (congrArg (· * _) ?_))
    rw [trF, Fintype.prod_unique, Category.id_comp, zpow_one]
end GlobalTheory.MatchCoord
