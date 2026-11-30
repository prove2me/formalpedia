-- Prove2me | solution 1 for GlobalTheory.TorusInvariance.exists_ratio_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:42:04.059798+00:00
-- url     : https://prove2.me/submissions/c87ee610-e261-4c7f-8239-31ab33221280

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Theorems.hex_59.hex_80.Thm_GlobalTheory_TorusInvariance_gm_pullTop
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_TorusInvariance_exists_ratio
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvariance
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TorusInvariance
theorem _root_.solution {S B B' : Scheme.{0}} {T H : Over S} [GrpObj H] (i : T ⟶ H) {M : LB B} {M' : LB B'}
    (hM : M.IsLB) (hM' : M'.IsLB) {F : H.left ⟶ B} {F' : H.left ⟶ B'} (u : LB.Iso (M'.pull F') (M.pull F))
    (hu : u.IsGen) (h : ∀ (Z : Over S) (t : Z ⟶ T) (y : Z ⟶ H), ((t ≫ i) * y).left ≫ F = y.left ≫ F)
    (h' : ∀ (Z : Over S) (t : Z ⟶ T) (y : Z ⟶ H), ((t ≫ i) * y).left ≫ F' = y.left ≫ F') :
    ∃ ρ : Γ((T ⊗ H).left, ⊤)ˣ, ∀ (Z : Over S) (t : Z ⟶ T) (y : Z ⟶ H) (z : Z.left) (j : M.ι) (j' : M'.ι),
      F (y.left z) ∈ M.U j → F' (y.left z) ∈ M'.U j' →
      gw u ((t ≫ i) * y).left z j (fun _ => j') =
        gm (𝟙 Z.left) z ⊤ (pullTop (lift t y) ρ) * gw u y.left z j (fun _ => j') := by
  obtain ⟨ρ, hρ⟩ := exists_ratio hM hM' u hu ((fst T H ≫ i) * snd T H).left (snd T H).left (h _ _ _) (h' _ _ _)
  refine ⟨ρ, fun Z t y z j j' m m' => ?_⟩
  have a : (lift t y).left ≫ (snd T H).left = y.left := by rw [← Over.comp_left, lift_snd]
  have b : (snd T H).left ((lift t y).left z) = y.left z := congrArg (fun g => g z) a
  have := hρ _ (lift t y).left z j j' (b.symm ▸ m) (b.symm ▸ m')
  rwa [a, ← Over.comp_left, MonObj.comp_mul, lift_fst_assoc, lift_snd, ← gm_pullTop] at this
end GlobalTheory.TorusInvariance
