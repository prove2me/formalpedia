-- Prove2me | solution 1 for GlobalTheory.TorsionFormCompare.finitePart_of_isFinitePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:42:45.003481+00:00
-- url     : https://prove2.me/submissions/caa576c4-579a-44b5-bbfc-1d3623030842

import Mathlib
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartOfIsFinitePart
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_TorsionFormCompare_tors_iff
import Theorems.hex_b2.hex_d5.Thm_GlobalTheory_TorsionFormCompare_isPull_iff_comp
import Theorems.hex_f7.hex_31.Thm_GlobalTheory_TorsionFormCompare_isSmulPt_unique
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_TorsionFormCompare_exists_represents
import Theorems.hex_9f.hex_66.Thm_GlobalTheory_TorsionFormCompare_isAdicColimit_of_isFinite
import Theorems.hex_70.hex_ea.Thm_GlobalTheory_TorsionFormCompare_formalEq_iff
import Theorems.hex_4e.hex_d9.Thm_GlobalTheory_TorsionFormCompare_coordOf_iff
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_52.hex_04.Thm_GlobalTheory_FormalPoint_IsPointOf_comp_fstG_eq
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_b5.hex_d9.Thm_GlobalTheory_TorusCoord_existsUnique_point
import Theorems.hex_df.hex_a9.Thm_GlobalTheory_TorusModel_existsUnique_point
import Theorems.hex_88.hex_2d.Thm_GlobalTheory_TorusModel_exists_ringAct
import Theorems.hex_c8.hex_88.Thm_GlobalTheory_TorusModel_isAdd_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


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
open GlobalTheory GlobalTheory.TorsionFormCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.KernelNoTorsion IsLocalRing
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {t : SAB H (Sp R)}
namespace GlobalTheory.TorsionFormCompare
theorem _root_.solution [IsNoetherianRing R] [IsLocalRing R] (hc : IsAdicComplete (maximalIdeal R) R)
    (P : PELUnif (maximalIdeal R) t) {k : ℕ} {N : Over (Sp R)} {g₀ : GtPt P.D.toPre N} {x₀ : N ⟶ t.G}
    (hN : FlatIsoUnitGenerator.IsFinitePart P.U.toUnifPre k N g₀ x₀) :
    ∃ φ : FlatTorsionIsomorphism.FinitePart P k, ∀ (T : Over (Sp R)) (g : FlatTorsionIsomorphism.GtTors P.D.toPre k T),
      ∃ h : T ⟶ N, GtPt.IsPull h.left g₀ g.g ∧ φ.h T g = h ≫ x₀ := by
  letI := H.starRing
  have hG := abelianSchemeLaws_all.1.globalFns
  obtain ⟨Gt, _, _, Φ, hΦ, -⟩ := exists_represents P.D.toPre
  obtain ⟨ρ, hρ⟩ := exists_ringAct hG P.oD hΦ
  obtain ⟨c₀, rfl⟩ := (Φ N).surjective g₀
  have hc₀ := (tors_iff hΦ k c₀).1 hN.gt_tors
  have hp := (formalEq_iff _ _ _).1 hN.formal
  have := hN.finite
  have := hN.flat
  have := hN.g_mono
  have univ : ∀ {T} (x : T ⟶ Gt), x ^ k = 1 → ∃! h : T ⟶ N, h ≫ c₀ = x := fun {T} x hx =>
    (existsUnique_congr fun h => isPull_iff_comp hΦ h c₀ x).1 (hN.gt_univ T _ ((tors_iff hΦ k x).2 hx))
  have tz : ∀ {T} (h : T ⟶ N), (h ≫ c₀) ^ k = 1 := fun h => by rw [← MonObj.comp_pow, hc₀, MonObj.comp_one]
  have canc : ∀ {T} {h h' : T ⟶ N}, h ≫ c₀ = h' ≫ c₀ → h = h' := fun {T h h'} e => (univ _ (tz h')).unique e rfl
  have pt : ∀ {T} (h : T ⟶ N), IsPointOf P.U.toUnifPre (Φ T (h ≫ c₀)) (h ≫ x₀) := fun h => hp.pull h (hΦ.1 _ _ h c₀)
  choose l hl using fun T (g : FlatTorsionIsomorphism.GtTors P.D.toPre k T) =>
    (univ ((Φ T).symm g.g) ((tors_iff hΦ k _).1 (by rw [Equiv.apply_symm_apply]; exact g.tors))).exists
  have hl' : ∀ T g, Φ T (l T g ≫ c₀) = g.g := fun T g => by rw [hl, Equiv.apply_symm_apply]
  have hNN : IsAdicColimit (maximalIdeal R) (N ⊗ N) := by
    have : IsFinite (N ⊗ N).hom := inferInstanceAs (IsFinite (pullback.fst N.hom N.hom ≫ N.hom))
    have : Flat (N ⊗ N).hom := inferInstanceAs (Flat (pullback.fst N.hom N.hom ≫ N.hom))
    exact isAdicColimit_of_isFinite hc _
  obtain ⟨m, hm, -⟩ := univ ((fst N N ≫ c₀) * (snd N N ≫ c₀)) (by rw [mul_pow, tz, tz, _root_.mul_one])
  have hm' : m ≫ x₀ = (fst N N ≫ x₀) * (snd N N ≫ x₀) :=
    (existsUnique_point _ hNN _).unique (pt m) (hm ▸ (pt _).mul hG (pt _) (hΦ.2 _ _ _))
  refine ⟨⟨fun T g => l T g ≫ x₀, fun T g => by rw [← MonObj.comp_pow, hN.g_tors, MonObj.comp_one],
    fun T T' f g g' h => ?_, fun T g g' g'' h => ?_, fun T a g g' h => ?_, fun T g g' h => ?_, fun T hT x hx => ?_,
    fun e T x g h => ?_⟩, fun T g => ⟨l T g, hl' T g ▸ hΦ.1 _ _ _ c₀, rfl⟩⟩
  · rw [← hl' T g, ← hl' T' g', isPull_iff_comp hΦ, ← Category.assoc] at h
    rw [← canc h, Category.assoc]
  · rw [← hl' T g, ← hl' T g', ← hl' T g''] at h
    have e := (Φ T).injective (isAdd_unique h (hΦ.2 T _ _))
    have : l T g'' = lift (l T g) (l T g') ≫ m := canc (by
      rw [e, Category.assoc, hm, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc])
    rw [this, Category.assoc, hm', MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]
  · have := ρ.hom a
    obtain ⟨n, hn, -⟩ := univ (c₀ ≫ ρ.act a) (by rw [← MonObj.pow_comp, hc₀, MonObj.one_comp])
    have hn' : n ≫ x₀ = x₀ ≫ t.act.act a :=
      (existsUnique_point _ (isAdicColimit_of_isFinite hc N) _).unique (pt n) (hn ▸ hp.smul hG P.lin a (hρ a _ _))
    rw [← hl' T g, ← hl' T g'] at h
    have e := (Φ T).injective (isSmulPt_unique hG h (hρ a T _))
    have : l T g' = l T g ≫ n := canc (by rw [e, Category.assoc, Category.assoc, hn])
    rw [this, Category.assoc, hn', Category.assoc]
  · have e : g.g = g'.g := by rw [← hl' T g, ← hl' T g', (cancel_mono x₀).1 h]
    cases g; cases g'; cases e; rfl
  · obtain ⟨h, rfl⟩ := hN.g_univ T hT x hx
    refine ⟨⟨Φ T (h ≫ c₀), (tors_iff hΦ k _).2 (tz h)⟩, ?_⟩
    exact congrArg (· ≫ x₀) (canc ((Φ T).injective (hl' T _)))
  · have h₁ := (coordOf_iff _ _ _).1 h
    rw [← hl' _ g] at h₁
    exact Over.OverMorphism.ext (((pt _).comp_fstG_eq h₁).trans (Category.id_comp _)).symm
end GlobalTheory.TorsionFormCompare
