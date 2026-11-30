-- Prove2me | solution 1 for GlobalTheory.exists_gtCoord_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:36:21.430984+00:00
-- url     : https://prove2.me/submissions/b9512751-58a1-44ae-9239-9f5cbe1f9534

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_9e.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_CancelSecAct
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Theorems.hex_63.hex_b9.Thm_GlobalTheory_TorusCoordPull_exists_pmaps
import Theorems.hex_1d.hex_3c.Thm_P2M_GlobalTheory_TorusCoordPull_O__pull_be9eb376d61b
import Theorems.hex_79.hex_e9.Thm_GlobalTheory_TorusCoordPull_mul_pull
import Theorems.hex_2a.hex_cc.Thm_GlobalTheory_TorusCoordPull_exists_grpPullback_thick
import Theorems.hex_cb.hex_f8.Thm_GlobalTheory_TorusCoordPull_unit_pull
import Theorems.hex_2c.hex_2e.Thm_GlobalTheory_TorusCoordPull_weight_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR TorusCoordPull
namespace GlobalTheory
theorem _root_.solution : GlobalFnsSt → ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (φ : R →+* R') (D : DegPre R) (D' : DegPre R') (hD : IsPullDeg φ D D') (I : Ideal R) (I' : Ideal R'), I.map φ ≤ I' → ∀ (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (G' : Over (Spec (CommRingCat.of R'))) [GrpObj G'] [IsCommMonObj G'] (bc : G' ≅ (Over.pullback (specOf φ)).obj G), IsMonHom bc.hom → ∀ (e : ℕ) (g : GtCoord I D e G) (h : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left) (q' : thickObj R' I' e G' ⟶ thickObj R' I' e D'.P.A) (i' : splitTorus (Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1)))) D'.X ⟶ thickObj R' I' e G'), h ≫ (fstG I e G).left = (fstG I' e G').left ≫ (bc.hom.left ≫ pullback.fst G.hom (specOf φ)) → (IsMonHom q' ∧ Flat q'.left ∧ Surjective q'.left ∧ IsAffineHom q'.left ∧ IsMonHom i' ∧ IsPullback i' (toUnit _) q' (η[thickObj R' I' e D'.P.A]) ∧ ((Over.map (thick R' I' e)).map q' ≫ D'.prBe I' e).left ≫ (hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf φ)) = h ≫ g.pG.left ∧ ∃ hT : (splitTorus (Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1)))) D'.X).left ⟶ (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.X).left, i'.left ≫ h = hT ≫ g.i.left ∧ ∀ x : D'.X, hT.appTop.hom (charUnit _ D.X (hD.xe x)).val = (charUnit _ D'.X x).val) → ∃ g' : GtCoord I' D' e G', g'.q = q' ∧ ((g').pG.left ≫ (hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf φ)) = h ≫ (g).pG.left ∧ ∀ x : D'.X, (∀ κ : Fin 4, D'.Oφ (g').pG x κ ≫ (hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf φ)) = h ≫ D.Oφ (g).pG (hD.xe x) κ) ∧ Geo.Tor.PMaps hD.w (D'.Oφ (g').pG x) (D.Oφ (g).pG (hD.xe x)) Oinvε ((g').t x) ((g).t (hD.xe x)) h) := by
  intro hG R R' _ _ _ _ φ D D' hD I I' _ G _ _ G' _ _ bc hbc e g h q' i' hh
    ⟨q_hom, q_flat, q_surj, q_aff, i_hom, hker, hp, hT, hi, hχ⟩
  obtain ⟨σ, gp⟩ := exists_grpPullback_thick φ I I' bc hbc e h hh
  have hw := (isGen_iff hD.w).1 hD.w_gen
  have hO := Oφ_pull hD g.pG ((Over.map (thick R' I' e)).map q' ≫ D'.prBe I' e) h hp
  choose a ha H using fun x : D'.X => exists_pmaps hw D.P.isLB D'.P.isLB (hO x) (g.t (hD.xe x)) (g.t_gen _)
  have e₂ : (Over.map (thick R' I' e)).map η[thickObj R' I' e G'] ≫
      ((Over.map (thick R' I' e)).map q' ≫ D'.prBe I' e) = 1 := by
    rw [← Category.assoc, ← Functor.map_comp, IsMonHom.one_hom]
    refine Over.OverMorphism.ext ((cubeMapOf (isGrpPullback_pullback D'.P.A (thick R' I' e))).e_comm.trans ?_)
    show thick R' I' e ≫ η[D'.P.A].left = (𝟙 _ ≫ thick R' I' e) ≫ η[D'.P.A].left
    rw [Category.id_comp]
  have aq : ((fst (splitTorus _ D'.X) (thickObj R' I' e G') ≫ i') * snd _ _) ≫ q' = snd _ _ ≫ q' := by
    rw [MonObj.mul_comp, Category.assoc, hker.w, ← Category.assoc, comp_toUnit, ← Hom.one_def, _root_.one_mul]
  have aO : (Over.map (thick R' I' e)).map (lift (fst (splitTorus _ D'.X) (thickObj R' I' e G') ≫ i') (snd _ _) ≫
        μ[thickObj R' I' e G']) ≫ ((Over.map (thick R' I' e)).map q' ≫ D'.prBe I' e) =
      (Over.map (thick R' I' e)).map (snd (splitTorus _ D'.X) (thickObj R' I' e G')) ≫
        ((Over.map (thick R' I' e)).map q' ≫ D'.prBe I' e) := by
    rw [← Category.assoc, ← Functor.map_comp, ← Hom.mul_def, aq, Functor.map_comp, Category.assoc]
  exact ⟨⟨q', q_hom, q_flat, q_surj, q_aff, i', i_hom, hker, a, ha,
    mul_pull hD g.pG ((Over.map (thick R' I' e)).map q' ≫ D'.prBe I' e) h hp hG g.t a H g.t_mul,
    fun χ => unit_pull hD g.pG _ h hp gp (H χ) e₂ (g.t_unit _),
    fun χ => weight_pull hD g.pG _ h hp gp (H χ) g.i i' hT hi (hχ χ) aO (g.t_weight _)⟩,
    rfl, hp, fun x => ⟨hO x, H x⟩⟩
end GlobalTheory
