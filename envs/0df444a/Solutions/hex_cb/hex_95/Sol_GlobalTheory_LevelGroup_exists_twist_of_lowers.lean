-- Prove2me | solution 1 for GlobalTheory.LevelGroup.exists_twist_of_lowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:45:27.607517+00:00
-- url     : https://prove2.me/submissions/89177aa0-5c12-4763-9444-61f06852bc59

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NsmulMemSmulTop
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_b3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsoDifferBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_b8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidClosed
import Definitions.hex_9c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTwistOfLowers
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_LevelGroup_spMap_inj
import Theorems.hex_d9.hex_ae.Thm_GlobalTheory_LevelGroup_eta_eq_of_point
import Theorems.hex_91.hex_fd.Thm_GlobalTheory_LevelGroup_etaA_eq_of_point
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_LevelGroup_pow_left_comp
import Theorems.hex_bf.hex_95.Thm_GlobalTheory_LevelGroup_pull_univ
import Theorems.hex_66.hex_7f.Thm_GlobalTheory_LevelFibre_exists_ptEquiv
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_25.hex_76.Thm_GlobalTheory_LevelFibre_exists_tate_push
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_70.hex_58.Thm_GlobalTheory_LevelFibre_level_split
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_LevelFibre_sab_cast
import Theorems.hex_7c.hex_bb.Thm_GlobalTheory_LevelFibre_sec_w
import Theorems.hex_b1.hex_94.Thm_GlobalTheory_LevelFibre_unitOn_injective
import Theorems.hex_a7.hex_59.Thm_GlobalTheory_LevelFibre_unit_left
import Theorems.hex_77.hex_78.Thm_GlobalTheory_Moduli_LevelAction_exists_comp_sabMap
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_ObjMaps_exists_sab_cancel
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ad.hex_e7.Thm_GlobalTheory_obj_isAbelianScheme_dim_rigidified_sym
import Theorems.hex_0a.hex_43.Thm_GlobalTheory_tateIso_differ_by_similitude
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1f.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_unitOn_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
namespace GlobalTheory.LevelGroup
theorem _root_.solution (hL : Out.Laws) (hpq : 1 ≤ D.p + D.q) (hd : l.Dvd l₂)
    (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) {k : Type} [Field k] [IsAlgClosed k] (y y' : Sp k ⟶ Xo.X)
    (t : SAB H (Sp k)) (mu : SABMap t Xo.univ.t y) (mu' : SABMap t Xo.univ.t y')
    (eM eA : D.La → (𝟙_ (Over (Sp k)) ⟶ t.G)) (hs : y ≫ Xo.s ≫ spMap jK = y' ≫ Xo.s ≫ spMap jK)
    (hl : Lowers l Xo.univ eM eA y mu.φ) (hl' : Lowers l Xo.univ eM eA y' mu'.φ) :
    ∃ g σ f, Twist Xo jK g σ f ∧ y ≫ f = y' := by
  obtain ⟨β, hβ⟩ := exists_spMap (y ≫ Xo.s)
  obtain ⟨β', hβ'⟩ := exists_spMap (y' ≫ Xo.s)
  have hb : β.comp jK = β'.comp jK := spMap_inj (by
    rw [← spMap_comp', ← spMap_comp', ← hβ, ← hβ', Category.assoc, Category.assoc, hs])
  obtain ⟨o, ⟨p⟩⟩ := pull_univ Xo.univ y'
  obtain ⟨p', hp'⟩ := sab_cast (Category.id_comp y').symm p.toSABMap
  obtain ⟨n', hn'⟩ := ObjMaps.exists_sab_cancel mu' p'
  obtain ⟨n, hn⟩ := exists_comp_sabMap n' mu (Category.id_comp y)
  have key : ∀ (τ : 𝟙_ (Over (Sp k)) ⟶ o.t.G) (τ₀ : 𝟙_ (Over Xo.X) ⟶ Xo.univ.t.G) (ε : 𝟙_ (Over (Sp k)) ⟶ t.G) (d : ℕ),
      τ.left ≫ p.toSABMap.φ = y' ≫ τ₀.left → ε.left ≫ mu'.φ = y' ≫ (τ₀ ^ d).left →
      (τ ^ d).left ≫ n.φ = ε.left ≫ mu.φ := fun τ τ₀ ε d h₁ h₂ => by
    have h₃ : (τ ^ d).left ≫ n'.φ = ε.left := by
      apply mu'.cart.1.hom_ext
      · rw [Category.assoc]
        exact ((congrArg _ (hn'.symm.trans hp')).trans (pow_left_comp p.toSABMap h₁ d)).trans h₂.symm
      · rw [Category.assoc, n'.cart.1.w, ← Category.assoc, sec_w, sec_w]
        exact Category.id_comp _
    rw [hn, ← Category.assoc, h₃]
  obtain ⟨-, J, hJζ, hJA, hJ⟩ := Xo.univ.geom k y β hβ
  obtain ⟨-, I, hIζ, hIA, hI⟩ := o.geom k (𝟙 _) β' ((Category.id_comp _).trans hβ')
  obtain ⟨e, he⟩ := exists_ptEquiv n.cart (𝟙 _) y (Category.id_comp y)
  obtain ⟨J', hJζ', hJ'⟩ := exists_tate_push n (𝟙 _) y (Category.id_comp y) e he I
  obtain ⟨h₁, h₂, h₃, h₄⟩ := obj_isAbelianScheme_dim_rigidified_sym E H D l₂ _ (baseKA l₂) _ Xo.s Xo.univ
  have := Xo.smooth
  have : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  have : IsLocallyNoetherian Xo.X := LocallyOfFiniteType.isLocallyNoetherian Xo.s
  let PA : Out.PolAV Xo.X :=
    { A := Xo.univ.t.G, isAb := h₁, g := _, smoothDim := h₂, L := Xo.univ.t.PP.L, isLB := Xo.univ.t.PP.isLB,
      rigid := h₃, sym := h₄, ample := Xo.univ.ample, ktriv := Xo.univ.ktriv }
  obtain ⟨g, hg⟩ := tateIso_differ_by_similitude E H D k _ _ _ (fun n p q a b _ hp hq ha hb =>
    unitOn_injective (((hL.weil _ PA n (Over.mk y)).1 p q hp hq).unique ha hb)) J J'
  have hel : ∀ τ : 𝟙_ (Over (Sp k)) ⟶ o.t.G, (e (toUnit _ ≫ τ)).left = τ.left ≫ n.φ := fun τ => by
    rw [he, unit_left, Category.id_comp]
  have hA : ∀ a, e (toUnit _ ≫ o.etaA a) = toUnit _ ≫ Xo.univ.etaA (g.f l₂.A a) := fun a => by
    rw [hIA, hJA, ← hJ', (hg _ l₂.A_pos).1]
  have hM : ∀ a, e (toUnit _ ≫ o.eta a) = toUnit _ ≫ Xo.univ.eta (g.f l₂.M a) := fun a => by
    obtain ⟨u, hu, v, hv, huv⟩ := level_split l₂
    have hcs : a = u • a + v • a := by rw [← add_smul, huv, one_smul]
    rw [hcs, o.eta_add, o.eta_ker _ (Submodule.smul_mem_smul hu trivial), map_add, Xo.univ.eta_add, map_smul, map_smul,
      Xo.univ.eta_ker _ (Submodule.smul_mem_smul hu trivial), _root_.one_mul, _root_.one_mul,
      hI _ (Submodule.smul_mem_smul hv trivial), hJ _ (Submodule.smul_mem_smul hv trivial), ← hJ',
      (hg _ (level_pos l₂)).1, map_smul]
  have hA' : ∀ a, (o.etaA a).left ≫ n.φ = y ≫ (Xo.univ.etaA (g.f l₂.A a)).left := fun a => by
    rw [← hel, hA, unit_left]
  have hM' : ∀ a, (o.eta a).left ≫ n.φ = y ≫ (Xo.univ.eta (g.f l₂.M a)).left := fun a => by
    rw [← hel, hM, unit_left]
  have hz : β (baseKA l₂).ζ ^ g.ν l₂.A = β' (baseKA l₂).ζ := by
    rw [← hJζ, ← hIζ, ← hJζ', (hg _ l₂.A_pos).2, Units.val_zpow_eq_zpow_val]
  obtain ⟨σ, hσ⟩ := exists_factor β β' (rho_of_fix hj hb) hz
  have fix : σ.comp jK = jK := RingHom.ext fun x => β.injective
    ((RingHom.congr_fun hσ (jK x)).trans (RingHom.congr_fun hb x).symm)
  have root : σ (baseKA l₂).ζ = (baseKA l₂).ζ ^ g.ν l₂.A := β.injective
    ((RingHom.congr_fun hσ _).trans (by rw [map_zpow₀, hz]))
  obtain ⟨f, ⟨hf, ν, a, b⟩, -⟩ := existsUnique_twist (Xo := Xo) hpq hj fix root
  refine ⟨g, σ, f, ⟨fix, root, fun x => eta_eq_of_point (lowUniv Xo hd hj) y ?_,
    fun x => etaA_eq_of_point (lowUniv Xo hd hj) y ?_, hf, ν, a, b⟩, ?_⟩
  · exact (pow_left_comp n (hM' x) _).symm.trans ((key _ _ _ _ (p.eta x) (hl'.1 x)).trans (hl.1 x))
  · exact (pow_left_comp n (hA' x) _).symm.trans ((key _ _ _ _ (p.etaA x) (hl'.2 x)).trans (hl.2 x))
  · obtain ⟨m, hm⟩ := exists_comp_sabMap n ν rfl
    refine (Xo.rep (Sp k) (y' ≫ Xo.s) inferInstance o).unique ⟨?_, ⟨⟨m, fun x => ?_, fun x => ?_⟩⟩⟩ ⟨rfl, ⟨p⟩⟩
    · rw [Category.assoc, hf, ← Category.assoc, hβ, hβ', spMap_comp', hσ]
    · show _ ≫ m.φ = _
      rw [hm, ← Category.assoc, hM', Category.assoc, a, Category.assoc]
    · show _ ≫ m.φ = _
      rw [hm, ← Category.assoc, hA', Category.assoc, b, Category.assoc]
end GlobalTheory.LevelGroup
