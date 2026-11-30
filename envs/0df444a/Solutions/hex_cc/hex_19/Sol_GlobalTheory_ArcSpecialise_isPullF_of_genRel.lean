-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.isPullF_of_genRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:10.2453+00:00
-- url     : https://prove2.me/submissions/80883020-47d1-4e28-9bfb-4193f44e4546

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}
variable {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ) {w : LB.Iso D'.P.L (D.P.L.pull Φ)}
    (hw : w.IsGen) {e : D.X ≃+ D'.X} {g₀ : GtPtF D F} {T : Over (Sp R')} {h : T.left ⟶ Sp F}
    {u : D.X → Γ(T.left, ⊤)ˣ} {g : GtPt D' T} (hb : g.b.left ≫ Φ = h ≫ g₀.b.left)
    (hv : ∀ χ χ', e χ = χ' →
      ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
        gm r z ⊤ (u χ) * val (g₀.s χ) (r ≫ h) z J =
          (∏ i, om w z J J' (r ≫ DegPre.gtφT D' T g.b χ' i) ^ DegPre.gtε i) * val (g.s χ') r z J')
    {F₁ : Type} [Field F₁] [Algebra (FractionRing R) F₁] [Algebra (FractionRing R') F₁] (r : Sp F₁ ⟶ T.left)
    (hr : r ≫ T.hom = (TF (R := R') F₁).hom)
    {g₁ : GtPtF D F₁} (hb₁ : g₁.b.left = (r ≫ h) ≫ g₀.b.left)
    (hs₁ : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (g₁.s χ) (LB.pullGen D.P.L _ _ (g₀.s χ) (r ≫ h)))
    {v : D.X → F₁ˣ} (huv : ∀ χ (y : Sp F₁), gm r y ⊤ (u χ) = unitStk y (v χ))
    {g' : GtPtF D' F₁} (H : GtRel w e v g₁ g') : GtPt.IsPullF F₁ r g g' := by
  let ρ : TF (R := R') F₁ ⟶ T := Over.homMk r hr
  have hb' : g'.b.left = r ≫ g.b.left := by
    refine gp.1.hom_ext ?_ ?_
    · exact ((H 0).1 2).trans (hb₁.trans ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hb.symm).trans
        (Category.assoc _ _ _).symm)))
    · exact (Over.w g'.b).trans (Over.w (ρ ≫ g.b)).symm
  refine ⟨hb', fun χ' => corr_of_val D'.P.isLB fun (y : Sp F₁) J' hJ' => ?_⟩
  obtain ⟨χ, rfl⟩ := e.surjective χ'
  obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB y
  have hb'' : g'.b = ρ ≫ g.b := Over.OverMorphism.ext hb'
  have pt : ∀ i, DegPre.gtφ D' F₁ g'.b (e χ) i = r ≫ DegPre.gtφT D' T g.b (e χ) i := fun i => by
    rw [hb'']
    fin_cases i
    · exact congrArg (fun q => q.left) ((congrArg (· * (ρ ≫ g.b)) (comp_cP D' ρ _).symm).trans
        (MonObj.comp_mul ρ (cP D' T (e χ)) g.b).symm)
    · exact congrArg (fun q => q.left) (comp_cP D' ρ _).symm
    · rfl
    · exact congrArg (fun q : TF (R := R') F₁ ⟶ D'.P.A => q.left) (MonObj.comp_one (M := D'.P.A) ρ).symm
  have a := ((genRel_val ((isGen_iff w).1 hw) D.P.isLB D'.P.isLB (g'.isGen _) (g₁.isGen _) (v χ)).1 (H χ)).2
    y J J' hJ hJ'
  have c := hv χ _ rfl _ r y J J' hJ hJ'
  have d : vS (g₁.s χ) y J = val (g₀.s χ) (r ≫ h) y J :=
    (val_corr hJ (hs₁ χ) _).trans ((val_pull hJ _ _ _).trans
      (congrArg (fun q => val (g₀.s χ) q y J) (Category.id_comp _)))
  have a' : (∏ i, om w y J J' (r ≫ DegPre.gtφT D' T g.b (e χ) i) ^ DegPre.gtε i) * vS (g'.s (e χ)) y J' =
      gm r y ⊤ (u χ) * val (g₀.s χ) (r ≫ h) y J :=
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => congrArg (fun q => om w y J J' q ^ DegPre.gtε i)
      (pt i).symm) rfl).trans (a.trans (congrArg₂ (· * ·) (huv χ y).symm d))
  exact (mul_left_cancel (a'.trans c)).trans ((congrArg (fun q => val (g.s (e χ)) q y J') (Category.id_comp r).symm).trans
    (val_pull hJ' _ _ _).symm)
end GlobalTheory.ArcSpecialise
