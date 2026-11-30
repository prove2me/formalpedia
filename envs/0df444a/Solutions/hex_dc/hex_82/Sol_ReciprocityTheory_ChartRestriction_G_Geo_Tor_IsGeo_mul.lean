-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsGeo.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:54.082493+00:00
-- url     : https://prove2.me/submissions/c5689ddb-df39-4ebe-ba81-d0d5abd3e25e

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {T T' : Over S} (σ : T' ⟶ T) (z : T'.left)
  (J : (T'.left ⟶ A.left) → L.L.ι)
variable {σ z J} (hJ : Good L.L z J) {k : ℕ} {x x' : T ⟶ A} {g g' : Th (T' ⟶ A) (T'.left.presheaf.stalk z)ˣ}
include hJ
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace IsGeo
theorem _root_.solution (h : IsGeo σ z J k x g) (h' : IsGeo σ z J k x' g') : IsGeo σ z J k (x * x') (g * g') := by
  obtain ⟨e, K, _, φ, ε, u, hu, hF, v⟩ := h
  obtain ⟨e', K', _, φ', ε', u', hu', hF', v'⟩ := h'
  refine ⟨by rw [Th.adapted_frame_mul_vecMulVec, e, e', MonObj.comp_mul], _, inferInstance, _, _,
    LB.mulGen L.L _ _ _ _ u (LB.pullGen L.L _ _ u' (translT A x).left),
    mulGen_isGen _ _ _ _ _ _ _ hu (pullGen_isGen _ _ _ _ hu' _), fun U _ h => ?_, fun y => ?_⟩
  · refine (prod_sum₂ (K := K) (K' := K') (U := U) _ (hF U h) (hF' U fun q => h ((translT A x).left ≫ q))).trans ?_
    have a : translT A x ≫ snd T A = (fst T A ≫ x) * snd T A := lift_snd _ _
    have b : translT A x ≫ fst T A = fst T A := lift_fst _ _
    simp only [← Over.comp_left, MonObj.comp_mul, ← Category.assoc, a, b]
    rw [mul_left_comm (fst T A ≫ x'), ← _root_.mul_assoc (fst T A ≫ x), _root_.mul_assoc, inv_mul_cancel_left]
  · rw [val_mul hJ, val_pull hJ, ← Over.comp_left, lift_transl, v, v', Th.mul_f, e, mul_comm y]
end IsGeo
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
