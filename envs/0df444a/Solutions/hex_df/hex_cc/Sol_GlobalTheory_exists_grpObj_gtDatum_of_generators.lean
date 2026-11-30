-- Prove2me | solution 1 for GlobalTheory.exists_grpObj_gtDatum_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:45:37.848173+00:00
-- url     : https://prove2.me/submissions/53415067-f1cc-4c2a-97f8-9323d3389776

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_0d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GeneratorSchemeProperties
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGrpObjSplitExtensionOfGenerators
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_GeneratorLaw_compat_iff
import Theorems.hex_1a.hex_c7.Thm_GlobalTheory_GeneratorLaw_gm_appLE
import Theorems.hex_0b.hex_c4.Thm_GlobalTheory_GeneratorLaw_gm_char
import Theorems.hex_e2.hex_53.Thm_GlobalTheory_GeneratorLaw_hom_ext_basis
import Theorems.hex_5c.hex_ee.Thm_GlobalTheory_GeneratorLaw_constr_basis
import Theorems.hex_e0.hex_1d.Thm_GlobalTheory_GeneratorLaw_exists_law
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_GeneratorLaw_gm_of_nv
import Theorems.hex_7f.hex_b8.Thm_GlobalTheory_GeneratorLaw_unit_norm
import Theorems.hex_7a.hex_e3.Thm_GlobalTheory_isAffineOpen_and_bijective_of_weight_units
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_splitTorusPointsEquiv_val
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.GeneratorLaw
namespace GlobalTheory
theorem _root_.solution :
    GlobalFnsSt → ∀ (S : Scheme.{0}) (E : SplitExt S) (G : Scheme.{0}) (q : G ⟶ E.B.left), letI := E.free; letI := E.finite; let B := E.B.left; let N := fun k => (E.O (E.basis k)).L; ∀ (u : ∀ k (i : (N k).ι), Γ(G, q ⁻¹ᵁ (N k).U i)ˣ), ((∀ k i i', res (Scheme.Hom.preimage_mono q (inf_le_right : (N k).U i ⊓ (N k).U i' ≤ (N k).U i')) (u k i') = pullU q _ ((N k).g i i') * res (Scheme.Hom.preimage_mono q (inf_le_left : (N k).U i ⊓ (N k).U i' ≤ (N k).U i)) (u k i)) ∧ ∀ (Z : Scheme.{0}) (b : Z ⟶ B) (s : ∀ k (i : (N k).ι), Γ(Z, b ⁻¹ᵁ (N k).U i)ˣ), (∀ k i i', res (Scheme.Hom.preimage_mono b (inf_le_right : (N k).U i ⊓ (N k).U i' ≤ (N k).U i')) (s k i') = pullU b _ ((N k).g i i') * res (Scheme.Hom.preimage_mono b (inf_le_left : (N k).U i ⊓ (N k).U i' ≤ (N k).U i)) (s k i)) → ∃! g : Z ⟶ G, ∃ hg : g ≫ q = b, ∀ k i, (g.appLE (q ⁻¹ᵁ (N k).U i) (b ⁻¹ᵁ (N k).U i) (by rw [← hg]; exact le_rfl)).hom (u k i).val = (s k i).val) → IsAffineHom q → Flat q → Surjective q → ∃ (_ : GrpObj (Over.mk (q ≫ E.B.hom))), IsCommMonObj (Over.mk (q ≫ E.B.hom)) ∧ ∃ d : E.GtDatum (Over.mk (q ≫ E.B.hom)), d.q.left = q := by
  intro hG S E G q
  letI := E.free
  letI := E.finite
  intro B N u ⟨hu, hU⟩ ha hf hs
  haveI := E.isAbelian.comm
  let q' : Over.mk (q ≫ E.B.hom) ⟶ E.B := Over.homMk q rfl
  obtain ⟨_, hc, hq, hn, i, hi, hk, act⟩ := exists_law (O := fun k => E.O (E.basis k)) (q := q') (u := u) hG
    E.isAbelian (fun k => E.primitive _) hu hU E.basis
  have key : ∀ (W : Over S) (t : W ⟶ splitTorus S E.X) (g : W ⟶ Over.mk (q ≫ E.B.hom)) k (z : W.left) a,
      q (g.left z) ∈ (N k).U a → gm ((t ≫ i) * g).left z (q ⁻¹ᵁ (N k).U a) (u k a) =
        gm t.left z ⊤ (charUnit S E.X (E.basis k)) * gm g.left z (q ⁻¹ᵁ (N k).U a) (u k a) :=
    fun W t g k z a h => (gm_of_nv (act W t g).1 (act W t g).2 k z a h).choose_spec
  have pt : ∀ (W : Over S) (t : W ⟶ splitTorus S E.X) (g : W ⟶ Over.mk (q ≫ E.B.hom)),
      ((t ≫ i) * g).left ≫ q = g.left ≫ q := fun W t g => congrArg (·.left) (act W t g).1
  refine ⟨_, hc, ⟨q', i, hq, hi, hf, hs, ha, hk,
    fun j k => res (Scheme.Hom.preimage_mono q (E.chart_le j k)) (u k (j k)), fun j V hV h => ?_,
    fun j j' k => ?_, fun j => ?_, fun j k => ?_, fun j k => ?_⟩, rfl⟩
  · refine (GlobalTheory.isAffineOpen_and_bijective_of_weight_units S E.X _ E.B q' i hq hi hf hs
      (inferInstanceAs (QuasiCompact q)) hk V hV _ fun χ Z t g h₁ h₂ => ?_).2
    let w : Multiplicative E.X →* Γ(G, q ⁻¹ᵁ V)ˣ := AddMonoidHom.toMultiplicativeLeft
      (E.basis.constr ℤ fun k => Additive.ofMul (res (Scheme.Hom.preimage_mono q h)
        (res (Scheme.Hom.preimage_mono q (E.chart_le j k)) (u k (j k))))).toAddMonoidHom
    have hw' : ∀ k, w (Multiplicative.ofAdd (E.basis k)) = res (Scheme.Hom.preimage_mono q h)
        (res (Scheme.Hom.preimage_mono q (E.chart_le j k)) (u k (j k))) := fun k => constr_basis _ _ k
    have := hom_ext_basis E.basis (f := (GlobalTheory.GenScheme.pb ((t ≫ i) * g).left _ ⊤ h₁).comp w)
      (g := GlobalTheory.splitTorusPointsEquiv S E.X Z t * (GlobalTheory.GenScheme.pb g.left _ ⊤ h₂).comp w) fun k => by
        refine unit_ext fun z _ => ?_
        rw [MonoidHom.mul_apply, map_mul, ← gm_char]
        have z₂ : g.left z ∈ q ⁻¹ᵁ V := h₂ trivial
        have ev : ∀ (f : Z.left ⟶ G) (hf : ⊤ ≤ f ⁻¹ᵁ q ⁻¹ᵁ V), gm (𝟙 Z.left) z ⊤
            (GlobalTheory.GenScheme.pb f _ ⊤ hf (w (Multiplicative.ofAdd (E.basis k)))) =
            gm f z (q ⁻¹ᵁ (N k).U (j k)) (u k (j k)) := fun f hf => by
          have hz : f z ∈ q ⁻¹ᵁ V := hf trivial
          rw [gm_appLE _ _ z _ ⊤ _ trivial, Category.id_comp, hw']
          exact (gm_res _ z _ hz _).trans (gm_res f z _ (Scheme.Hom.preimage_mono q h hz) _)
        exact (ev _ h₁).trans ((key Z t g k z (j k) (E.chart_le j k (h z₂))).trans (congrArg _ (ev _ h₂).symm))
    rw [← GlobalTheory.splitTorusPointsEquiv_val]
    exact congrArg Units.val (DFunLike.congr_fun this (Multiplicative.ofAdd χ))
  · refine unit_ext fun z hz => ?_
    have := (compat_iff _).1 (hu k) _ (𝟙 G) z (j k) (j' k) (E.chart_le j k hz.1) (E.chart_le j' k hz.2)
    refine ((gm_res (𝟙 G) z _ hz _).trans (gm_res (𝟙 G) z _ hz.2 _)).trans (this.trans (Eq.symm ?_))
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) ((gm_pull (𝟙 G) q z _ hz _).trans (gm_res _ z _ hz _))
      ((gm_res (𝟙 G) z _ hz _).trans (gm_res (𝟙 G) z _ hz.1 _)))
  · exact le_of_eq (congrArg (· ⁻¹ᵁ E.chart j) (pt _ (fst _ _) (snd _ _)).symm)
  · refine unit_ext fun z hz => ?_
    have hz' : ((fst _ _ ≫ i) * snd (splitTorus S E.X) _).left z ∈ q ⁻¹ᵁ E.chart j :=
      le_of_eq (congrArg (· ⁻¹ᵁ E.chart j) (pt _ (fst _ _) (snd _ _)).symm) hz
    have := key _ (fst _ _) (snd _ _) k z (j k) (E.chart_le j k hz)
    refine ((gm_res _ z _ hz _).trans ((gm_pull (𝟙 _) _ z _ hz' _).trans ((gm_res _ z _ hz' _).trans ?_)))
    refine Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·)
      ((gm_res _ z _ hz _).trans (gm_pull (𝟙 _) _ z ⊤ trivial _))
      ((gm_pull (𝟙 _) _ z _ hz _).trans (gm_res _ z _ hz _)))).symm
    simpa only [Category.id_comp] using this
  · refine unit_ext fun z hz => ?_
    have := unit_norm (O := fun k => E.O (E.basis k)) (q := q') (u := u) hn k z (j k) (mem_pull.1 hz.2)
    refine (map_mul _ _ _).trans (Eq.trans (congrArg₂ (· * ·)
      ((gm_res _ z _ hz _).trans ((gm_pull (𝟙 _) _ z _ hz.1 _).trans (gm_res _ z _ hz.1 _)))
      (gm_res _ z _ hz _)) ?_)
    rw [map_one, Category.id_comp]
    exact this
end GlobalTheory
