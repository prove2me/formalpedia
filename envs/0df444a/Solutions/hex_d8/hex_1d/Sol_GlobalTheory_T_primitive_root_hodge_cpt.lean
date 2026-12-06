-- Prove2me | solution 1 for GlobalTheory.T.primitive_root_hodge_cpt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:13:14.960027+00:00
-- url     : https://prove2.me/submissions/f3b3db0d-c3cd-478f-8a2f-d316b7cfd73c

import Mathlib
import Definitions.hex_b8.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCpt
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_b7.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCptStatement
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_HF_fullTorsion_push
import Theorems.hex_f1.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_HF_genWeil_move
import Theorems.hex_80.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_HF_torsion_of_tate
import Theorems.hex_83.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_ef_dvd
import Theorems.hex_01.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_epi_spMap_field
import Theorems.hex_9b.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_exists_common_closed
import Theorems.hex_b5.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_obj_tate_at
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_spMap_comp_of
import Theorems.hex_74.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_tors_finite
import Theorems.hex_0f.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_XR_tateIsoAt_move
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_52.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_move
import Theorems.hex_56.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_unique
import Theorems.hex_4d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_theta_move
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
private theorem gm_unitRes' {S : Scheme} {T : Over S} (V : T.left.Opens) {Z : Scheme}
    (r : Z ⟶ (Out.overRes V).left) (z : Z) (a : (↑(T.left.presheaf.obj (Opposite.op ⊤)))ˣ) :
    gm r z ⊤ (Out.unitRes V a) = gm (r ≫ V.ι) z ⊤ a :=
  gm_pull r V.ι z ⊤ trivial a
end GlobalTheory.CompanionTheory.Ar
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
private theorem unitOn_units_map {k M : Type} [Field k] [Field M] (j : k →+* M) (c : kˣ) :
    unitOn (Units.map j.toMonoidHom c) = Units.map (spMap j).appTop.hom (unitOn c) := by
  ext
  show (Scheme.ΓSpecIso (CommRingCat.of M)).inv.hom (j c) =
    (Spec.map (CommRingCat.ofHom j)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
  exact congrArg (fun g => g.hom (c : k)) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j))
end GlobalTheory.CompanionTheory.Ar
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
theorem weilIs_fieldExt : ∀ {X : Scheme.{0}} (G : Over X) [GrpObj G] [IsCommMonObj G] (L : LB G.left), L.IsLB → ∀ (k M : Type) [Field k] [Field M] (j : k →+* M) (q : Sp k ⟶ X) (q' : Sp M ⟶ X), q' = spMap j ≫ q → ∀ (n : ℤ) (x y : Over.mk q ⟶ G) (x' y' : Over.mk q' ⟶ G), x'.left = spMap j ≫ x.left → y'.left = spMap j ≫ y.left → ∀ (c : kˣ) (c' : Mˣ), Out.WeilIs G L n x y (unitOn c) → Out.WeilIs G L n x' y' (unitOn c') → c' = Units.map j.toMonoidHom c := by
  intro X G _ _ L hL k M _ _ j q q' hq n x y x' y' hx hy c c' h1 h2
  let p' : (Over.mk q').left := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum M)
  obtain ⟨V', hpV', -, H2⟩ := h2 p'
  obtain ⟨V, hpV, ⟨θx₀, θy₀, hθx₀, hθy₀⟩, H1'⟩ := h1 ((spMap j).base p')
  have H1 := H1' θx₀ θy₀ hθx₀ hθy₀
  have key : ∀ I : Ideal k, I.IsPrime → I = ⊥ := fun I _ => Ideal.eq_bot_of_prime I
  have hall : ∀ z : (Over.mk q).left, z ∈ V := by
    intro z
    have hz : z = (spMap j).base p' := by
      apply PrimeSpectrum.ext
      exact (key z.asIdeal z.isPrime).trans (key _ ((spMap j).base p').isPrime).symm
    rw [hz]; exact hpV
  let τ : (Out.overRes V').left ⟶ (Out.overRes V).left :=
    IsOpenImmersion.lift V.ι (V'.ι ≫ spMap j) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact hall _)
  have hτι : τ ≫ V.ι = V'.ι ≫ spMap j := IsOpenImmersion.lift_fac _ _ _
  have hτ : τ ≫ (Out.overRes V).hom = (Out.overRes V').hom ≫ 𝟙 X := by
    change τ ≫ (V.ι ≫ q) = (V'.ι ≫ q') ≫ 𝟙 X
    rw [← Category.assoc, hτι, hq]
    simp
  haveI : IsMonHom (Iso.refl G).hom := by
    show IsMonHom (𝟙 G)
    infer_instance
  have hp : IsGrpPullback G G (𝟙 X) (𝟙 G.left) :=
    (isGrpPullback_of_iso (Iso.refl G)).congr rfl (by simp)
  obtain ⟨w, hw⟩ : LBIso L (L.pull (𝟙 G.left)) :=
    LBIso.chartPull (chartPullId L) (chartPullPull L (𝟙 _) (𝟙 _) rfl) (GlobalTheory.PolBaseChange.lbIso_refl hL)
  have hxpt : τ ≫ θx₀.pt.left = (Out.overResι V' ≫ x').left ≫ 𝟙 G.left := by
    rw [hθx₀]
    change τ ≫ (V.ι ≫ x.left) = (V'.ι ≫ x'.left) ≫ 𝟙 G.left
    rw [hx, Category.comp_id, ← Category.assoc τ, hτι, Category.assoc]
  have hypt : τ ≫ θy₀.pt.left = (Out.overResι V' ≫ y').left ≫ 𝟙 G.left := by
    rw [hθy₀]
    change τ ≫ (V.ι ≫ y.left) = (V'.ι ≫ y'.left) ≫ 𝟙 G.left
    rw [hy, Category.comp_id, ← Category.assoc τ, hτι, Category.assoc]
  obtain ⟨θx, hθx, hPx⟩ := ReciprocityTheory.ChartRestriction.G.H1.exists_theta_move hp τ hτ hL hL w hw n (Out.overResι V' ≫ x') θx₀ hxpt
  obtain ⟨θy, hθy, hPy⟩ := ReciprocityTheory.ChartRestriction.G.H1.exists_theta_move hp τ hτ hL hL w hw n (Out.overResι V' ≫ y') θy₀ hypt
  have hgm : ∀ (Z : Scheme) (r : Z ⟶ (Out.overRes V').left) (z : Z),
      gm (r ≫ τ) z ⊤ (Out.unitRes V (unitOn c)) =
        gm r z ⊤ (Out.unitRes V' (unitOn (Units.map j.toMonoidHom c))) := by
    intro Z r z
    rw [gm_unitRes', gm_unitRes', unitOn_units_map]
    erw [gm_pull (r ≫ V'.ι) (spMap j) z ⊤ trivial (unitOn c)]
    rw [Category.assoc, hτι, Category.assoc]
  have HC := ReciprocityTheory.ChartRestriction.G.H1.commIsOf_move hp τ hτ hL hL w n θx₀ θy₀ θx θy
    (by rw [hθx]; exact hxpt) (by rw [hθy]; exact hypt) hPx hPy _ _ hgm H1
  have HC2 := H2 θx θy hθx hθy
  have heq := ReciprocityTheory.ChartRestriction.G.H1.commIsOf_unique hL θx θy _ _ HC2 HC
  let pt : (Out.overRes V').left := ⟨p', hpV'⟩
  have e := (gm_unitRes' V' (𝟙 (Out.overRes V').left) pt (unitOn c')).symm.trans
    ((congrArg (gm (𝟙 (Out.overRes V').left) pt ⊤) heq).trans
      (gm_unitRes' V' (𝟙 (Out.overRes V').left) pt _))
  have e' := (gm_val (𝟙 (Out.overRes V').left ≫ V'.ι) pt ⊤ trivial (unitOn c')).symm.trans
    ((congrArg Units.val e).trans
      (gm_val (𝟙 (Out.overRes V').left ≫ V'.ι) pt ⊤ trivial _))
  apply Units.ext
  refine (RingHom.injective
    (((Out.overRes V').left.presheaf.germ ((TopologicalSpace.Opens.map (𝟙 (Out.overRes V').left ≫ V'.ι).base).obj ⊤)
      pt trivial).hom.comp
      (((𝟙 (Out.overRes V').left ≫ V'.ι).app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of M)).inv.hom))) ?_
  have e'' := by simpa [unitOn] using e'
  exact e''
end GlobalTheory.CompanionTheory.Ar
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.weil_pairing_base_change_unit : ∀ {X : Scheme.{0}} (G : Over X) [GrpObj G] [IsCommMonObj G] (L : LB G.left), L.IsLB → ∀ (k M : Type) [Field k] [Field M] (j : k →+* M) (q : Sp k ⟶ X) (q' : Sp M ⟶ X), q' = spMap j ≫ q → ∀ (n : ℤ) (x y : Over.mk q ⟶ G) (x' y' : Over.mk q' ⟶ G), x'.left = spMap j ≫ x.left → y'.left = spMap j ≫ y.left → ∀ (c : kˣ) (c' : Mˣ), Out.WeilIs G L n x y (unitOn c) → Out.WeilIs G L n x' y' (unitOn c') → c' = Units.map j.toMonoidHom c := by
  first | exact @GlobalTheory.CompanionTheory.Ar.weilIs_fieldExt | exact GlobalTheory.CompanionTheory.Ar.weilIs_fieldExt | (intros; apply GlobalTheory.CompanionTheory.Ar.weilIs_fieldExt <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.WeilObj
theorem genWeil_of_obj : Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B : Type) [CommRing B] (b : Base l B) (S X : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (t : SAB H X) (f : S ⟶ X) (_ : SABMap o.t t f) (Ω : Type) [Field Ω] [CharZero Ω] (ξ₀ : Sp Ω ⟶ S) (n : ℕ), 1 ≤ n → FullTorsion t.G (ξ₀ ≫ f) n → (∃ ζ : Ω, IsPrimitiveRoot ζ n) → ∃ e, GenWeil t.G t.PP.L (ξ₀ ≫ f) n e := by
  intro _ E _ _ _ H D l B _ b S X s o t f m Ω _ _ ξ₀ n hn hFT hζ
  obtain ⟨ζ, hζ⟩ := hζ
  classical
  have hn0 : 0 < n := hn
  haveI : NeZero n := ⟨by omega⟩
  have hL : t.PP.L.IsLB := t.PP.isLB
  let K := AlgebraicClosure Ω
  let iK : Ω →+* K := algebraMap Ω K
  haveI : CharZero K := charZero_of_injective_algebraMap iK.injective
  haveI : Epi (spMap iK) := epi_spMap_field Ω K iK
  have tors : ∀ {k : Type} [Field k] (i : Ω →+* k) (x : Over.mk (ξ₀ ≫ f) ⟶ t.G), x ^ n = 1 →
      (extPt (ξ₀ ≫ f) i ≫ x) ^ n = 1 := fun i x hx => by rw [← MonObj.comp_pow, hx, MonObj.comp_one]
  have inj : ∀ x x' : Over.mk (ξ₀ ≫ f) ⟶ t.G, extPt (ξ₀ ≫ f) iK ≫ x = extPt (ξ₀ ≫ f) iK ≫ x' → x = x' :=
    fun x x' h => by
      have h' : spMap iK ≫ x.left = spMap iK ≫ x'.left := congrArg CommaMorphism.left h
      exact Over.OverMorphism.ext ((cancel_epi (spMap iK)).1 h')
  have geo := obj_tate_at E H D l B b S X s o t f m Ω ξ₀
  have exk : ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (xk gk : Over.mk (spMap i ≫ ξ₀ ≫ f) ⟶ t.G),
      xk ^ n = 1 → gk ^ n = 1 → ∃ c : kˣ, c ^ n = 1 ∧ Out.WeilIs t.G t.PP.L n xk gk (unitOn c) := by
    intro k _ _ i xk gk hx hg
    obtain ⟨ζk, ev, hp, -, -, hon, hw⟩ := geo k i n hn0
    obtain ⟨a, rfl⟩ := (hon xk).1 hx
    obtain ⟨c, rfl⟩ := (hon gk).1 hg
    refine ⟨ζk ^ D.EF a c, ?_, hw a c⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
  have valK : ∀ x g : Over.mk (ξ₀ ≫ f) ⟶ t.G, ∃ u : Ωˣ, x ^ n = 1 → g ^ n = 1 →
      Out.WeilIs t.G t.PP.L n (extPt (ξ₀ ≫ f) iK ≫ x) (extPt (ξ₀ ≫ f) iK ≫ g)
        (unitOn (Units.map iK.toMonoidHom u)) := by
    intro x g
    by_cases h : x ^ n = 1 ∧ g ^ n = 1
    · obtain ⟨c, hc, hw⟩ := exk K iK _ _ (tors iK x h.1) (tors iK g h.2)
      have hζK : IsPrimitiveRoot (iK ζ) n := hζ.map_of_injective iK.injective
      obtain ⟨j, -, hj⟩ := hζK.eq_pow_of_pow_eq_one (ξ := (c : K))
        (by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one])
      have hne : ζ ^ j ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
      refine ⟨Units.mk0 (ζ ^ j) hne, fun _ _ => ?_⟩
      have : Units.map iK.toMonoidHom (Units.mk0 (ζ ^ j) hne) = c := by
        ext; simp [← hj]
      rw [this]; exact hw
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose e he using valK
  have char : ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (x g : Over.mk (ξ₀ ≫ f) ⟶ t.G), x ^ n = 1 →
      g ^ n = 1 → ∀ (xk gk : Over.mk (spMap i ≫ ξ₀ ≫ f) ⟶ t.G) (c : kˣ), xk.left = spMap i ≫ x.left →
      gk.left = spMap i ≫ g.left → Out.WeilIs t.G t.PP.L n xk gk (unitOn c) →
      c = Units.map i.toMonoidHom (e x g) := by
    intro k _ _ i x g hx hg xk gk c hxk hgk hc
    obtain ⟨M, _, _, j, j', hjj⟩ := exists_common_closed Ω k K i iK
    have hq : spMap (j.comp i) ≫ ξ₀ ≫ f = spMap j ≫ spMap i ≫ ξ₀ ≫ f := by
      rw [spMap_comp_of, Category.assoc]
    have hq' : spMap (j.comp i) ≫ ξ₀ ≫ f = spMap j' ≫ spMap iK ≫ ξ₀ ≫ f := by
      rw [hjj, spMap_comp_of, Category.assoc]
    obtain ⟨cM, -, hcM⟩ := exk M (j.comp i) (extPt (ξ₀ ≫ f) (j.comp i) ≫ x) (extPt (ξ₀ ≫ f) (j.comp i) ≫ g)
      (tors _ x hx) (tors _ g hg)
    have e1 := GlobalTheory.T.weil_pairing_base_change_unit t.G t.PP.L hL k M j _ _ hq n xk gk (extPt (ξ₀ ≫ f) (j.comp i) ≫ x)
      (extPt (ξ₀ ≫ f) (j.comp i) ≫ g)
      (show spMap (j.comp i) ≫ x.left = spMap j ≫ xk.left by rw [hxk, spMap_comp_of, Category.assoc])
      (show spMap (j.comp i) ≫ g.left = spMap j ≫ gk.left by rw [hgk, spMap_comp_of, Category.assoc]) c cM hc hcM
    have e2 := GlobalTheory.T.weil_pairing_base_change_unit t.G t.PP.L hL K M j' _ _ hq' n (extPt (ξ₀ ≫ f) iK ≫ x) (extPt (ξ₀ ≫ f) iK ≫ g)
      (extPt (ξ₀ ≫ f) (j.comp i) ≫ x) (extPt (ξ₀ ≫ f) (j.comp i) ≫ g)
      (show spMap (j.comp i) ≫ x.left = spMap j' ≫ (spMap iK ≫ x.left) by
        rw [hjj, spMap_comp_of, Category.assoc])
      (show spMap (j.comp i) ≫ g.left = spMap j' ≫ (spMap iK ≫ g.left) by
        rw [hjj, spMap_comp_of, Category.assoc]) _ cM (he x g hx hg) hcM
    have h3 := congrArg Units.val (e1.symm.trans e2)
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at h3
    apply Units.ext
    apply j.injective
    rw [h3]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    exact (RingHom.congr_fun hjj _).symm
  have hweil : ∀ x g, x ^ n = 1 → g ^ n = 1 → ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k)
      (xk gk : Over.mk (spMap i ≫ ξ₀ ≫ f) ⟶ t.G) (c : kˣ), xk.left = spMap i ≫ x.left →
      gk.left = spMap i ≫ g.left → (Out.WeilIs t.G t.PP.L n xk gk (unitOn c) ↔ (c : k) = i (e x g)) := by
    intro x g hx hg k _ _ i xk gk c hxk hgk
    constructor
    · intro h
      rw [char k i x g hx hg xk gk c hxk hgk h]
      rfl
    · intro h
      have hxk' : xk = extPt _ i ≫ x := Over.OverMorphism.ext hxk
      have hgk' : gk = extPt _ i ≫ g := Over.OverMorphism.ext hgk
      obtain ⟨c0, -, h0⟩ := exk k i xk gk (by rw [hxk']; exact tors i x hx) (by rw [hgk']; exact tors i g hg)
      have h1 := char k i x g hx hg xk gk c0 hxk hgk h0
      have hc : c = c0 := by
        rw [h1]; exact Units.ext (by rw [h]; rfl)
      rw [hc]; exact h0
  obtain ⟨ζK, ev, hpK, hadd, hker, hon, hwK⟩ := geo K iK n hn0
  have lift : ∀ a, ∃ x : Over.mk (ξ₀ ≫ f) ⟶ t.G, x ^ n = 1 ∧ extPt _ iK ≫ x = ev a := by
    intro a
    have ht : (ev a) ^ n = 1 := (hon _).2 ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := hFT K iK (ev a) ht
    have hxe : extPt _ iK ≫ x = ev a := Over.OverMorphism.ext hx.symm
    refine ⟨x, inj _ _ ?_, hxe⟩
    rw [MonObj.comp_pow, hxe, ht, MonObj.comp_one]
  have val : ∀ x g, x ^ n = 1 → g ^ n = 1 → ∀ a c, ev a = extPt _ iK ≫ x → ev c = extPt _ iK ≫ g →
      ζK ^ D.EF a c = Units.map iK.toMonoidHom (e x g) := fun x g hx hg a c ha hc =>
    char K iK x g hx hg (ev a) (ev c) _ (by rw [ha]; rfl) (by rw [hc]; rfl) (hwK a c)
  have coord : ∀ x : Over.mk (ξ₀ ≫ f) ⟶ t.G, x ^ n = 1 → ∃ a, ev a = extPt _ iK ≫ x :=
    fun x hx => (hon _).1 (tors iK x hx)
  have hl : ∀ x x' g, x ^ n = 1 → x' ^ n = 1 → g ^ n = 1 → e (x * x') g = e x g * e x' g := by
    intro x x' g hx hx' hg
    obtain ⟨a, ha⟩ := coord x hx
    obtain ⟨a', ha'⟩ := coord x' hx'
    obtain ⟨c, hc⟩ := coord g hg
    have hxx : (x * x') ^ n = 1 := by rw [mul_pow, hx, hx', _root_.one_mul]
    have h1 := val _ _ hxx hg (a + a') c (by rw [hadd, ha, ha', MonObj.comp_mul]) hc
    have h2 := val _ _ hx hg a c ha hc
    have h3 := val _ _ hx' hg a' c ha' hc
    apply Units.map_injective (f := iK.toMonoidHom) iK.injective
    rw [map_mul, ← h1, ← h2, ← h3, map_add, LinearMap.add_apply, zpow_add]
  have hr : ∀ x g g', x ^ n = 1 → g ^ n = 1 → g' ^ n = 1 → e x (g * g') = e x g * e x g' := by
    intro x g g' hx hg hg'
    obtain ⟨a, ha⟩ := coord x hx
    obtain ⟨c, hc⟩ := coord g hg
    obtain ⟨c', hc'⟩ := coord g' hg'
    have hgg : (g * g') ^ n = 1 := by rw [mul_pow, hg, hg', _root_.one_mul]
    have h1 := val _ _ hx hgg a (c + c') ha (by rw [hadd, hc, hc', MonObj.comp_mul])
    have h2 := val _ _ hx hg a c ha hc
    have h3 := val _ _ hx hg' a c' ha hc'
    apply Units.map_injective (f := iK.toMonoidHom) iK.injective
    rw [map_mul, ← h1, ← h2, ← h3, map_add, zpow_add]
  have hL4 := ef_dvd E H D n
  have zeroOf : ∀ a c, ζK ^ D.EF a c = 1 → (n : ℤ) ∣ D.EF a c := fun a c h => (hpK.zpow_eq_one_iff_dvd _).1 h
  have nondegR : ∀ g, g ^ n = 1 → (∀ x, x ^ n = 1 → e x g = 1) → g = 1 := by
    intro g hg h
    obtain ⟨c, hc⟩ := coord g hg
    obtain ⟨c', rfl⟩ := hL4.2 c fun a => by
      obtain ⟨x, hx, hxa⟩ := lift a
      apply zeroOf
      rw [val x g hx hg a _ hxa.symm hc, h x hx, map_one]
    apply inj
    rw [MonObj.comp_one, ← hc]
    exact (hker _).2 ⟨c', rfl⟩
  have nondegL : ∀ x, x ^ n = 1 → (∀ g, g ^ n = 1 → e x g = 1) → x = 1 := by
    intro x hx h
    obtain ⟨a, ha⟩ := coord x hx
    obtain ⟨a', rfl⟩ := hL4.1 a fun c => by
      obtain ⟨g, hg, hgc⟩ := lift c
      apply zeroOf
      rw [val x g hx hg _ c ha hgc.symm, h g hg, map_one]
    apply inj
    rw [MonObj.comp_one, ← ha]
    exact (hker _).2 ⟨a', rfl⟩
  have finK : Finite {y : Over.mk (spMap iK ≫ ξ₀ ≫ f) ⟶ t.G // y ^ n = 1} :=
    tors_finite E H D _ n hn0 ev hadd (fun a => (hker _).2 ⟨a, rfl⟩) (fun y hy => (hon y).1 hy)
  have hfin : Finite {x : Over.mk (ξ₀ ≫ f) ⟶ t.G // x ^ n = 1} :=
    Finite.of_injective (fun x => (⟨extPt _ iK ≫ x.1, tors iK x.1 x.2⟩ :
      {y : Over.mk (spMap iK ≫ ξ₀ ≫ f) ⟶ t.G // y ^ n = 1}))
      (fun x x' h => Subtype.ext (inj _ _ (congrArg Subtype.val h)))
  refine ⟨e, hfin, hl, hr, ?_, nondegR, hweil⟩
  intro χ hχ
  let T : Subgroup (Over.mk (ξ₀ ≫ f) ⟶ t.G) := (powMonoidHom n).ker
  haveI : Finite T := hfin
  let ch : T → (T →* Kˣ) := fun x => MonoidHom.mk' (fun g => Units.map iK.toMonoidHom (e x g)) fun g g' => by
    show Units.map iK.toMonoidHom (e x (g * g')) = _
    rw [hr _ _ _ x.2 g.2 g'.2, map_mul]
  let Φ : T →* (T →* Kˣ) := MonoidHom.mk' ch fun x x' => by
    ext g : 1
    show Units.map iK.toMonoidHom (e ((x : Over.mk (ξ₀ ≫ f) ⟶ t.G) * x') g) =
      Units.map iK.toMonoidHom (e x g) * Units.map iK.toMonoidHom (e x' g)
    rw [← map_mul, hl _ _ _ x.2 x'.2 g.2]
  have hinj : Function.Injective Φ := (injective_iff_map_eq_one Φ).2 fun x hx =>
    Subtype.ext (nondegL x x.2 fun g hg => by
      have h1 : Units.map iK.toMonoidHom (e x g) = 1 := DFunLike.congr_fun hx ⟨g, hg⟩
      exact Units.map_injective (f := iK.toMonoidHom) iK.injective (h1.trans (map_one _).symm))
  haveI : NeZero ((Monoid.exponent T : ℕ) : K) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have hcard := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity T K
  haveI : Finite (T →* Kˣ) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  have hbij := hinj.bijective_of_nat_card_le hcard.le
  obtain ⟨x, hx⟩ := hbij.2 (MonoidHom.mk' (fun g : T => Units.map iK.toMonoidHom (χ g)) fun g g' => by
    show Units.map iK.toMonoidHom (χ ((g : Over.mk (ξ₀ ≫ f) ⟶ t.G) * g')) = _
    rw [hχ _ _ g.2 g'.2, map_mul])
  exact ⟨x, x.2, fun g hg => Units.map_injective (f := iK.toMonoidHom) iK.injective
    (DFunLike.congr_fun hx ⟨g, hg⟩).symm⟩
end GlobalTheory.CompanionTheory.Ar.WeilObj
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HF
theorem generic_torsion : Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (y₀ : Sp Ω ⟶ Xo.XF c) (p : ℕ) (ζ : Ωˣ), p ∈ S → 𝔐.ξ ≫ 𝔐.f = y₀ ≫ Y.j → IsPrimitiveRoot ζ (p ^ 𝔐.R p) → ∃ (τ : (Fin (D.p + D.q) → 𝓞 E) → (Over.mk 𝔐.ξ ⟶ 𝔐.t.G)) (ew : (Over.mk 𝔐.ξ ⟶ 𝔐.t.G) → (Over.mk 𝔐.ξ ⟶ 𝔐.t.G) → Ωˣ) (e : (Fin (D.p + D.q) → 𝓞 E) →+ (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ 𝔐.R p)), (∀ x x', τ (x + x') = τ x * τ x') ∧ (∀ (a : 𝓞 E) x, τ (a • x) = τ x ≫ 𝔐.t.act.act a) ∧ (∀ g, g ^ (p ^ 𝔐.R p) = 1 ↔ ∃ x, τ x = g) ∧ GenWeil 𝔐.t.G 𝔐.t.PP.L 𝔐.ξ (p ^ 𝔐.R p) ew ∧ (∀ x x', ew (τ x) (τ x') = ζ ^ (e x x').val) ∧ (∀ x, e x x = 0) ∧ (∀ (a : 𝓞 E) x x', e (a • x) x' = e x (RingOfIntegers.mapRingEquiv (HT.cmConj E) a • x')) ∧ (∀ φ : (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ 𝔐.R p), ∃ x, e x = φ) ∧ ∀ x, e x = 0 → ∃ x', x = (p ^ 𝔐.R p) • x' := by
  intro hW E _ _ _ H D l Xo c Y S Ω _ _ K _ J _ y 𝔐 y₀ p ζ hp hξ hζ
  have hN0 : 0 < p ^ 𝔐.R p := pow_pos (𝔐.S_prime p hp).pos _
  have hFT0 : FullTorsion Y.t.G (y₀ ≫ Y.j) (p ^ 𝔐.R p) :=
    fullTorsion_push Y.t 𝔐.t 𝔐.f 𝔐.m 𝔐.ξ _ hξ.symm _ (𝔐.tors p hp)
  have hζΩ : IsPrimitiveRoot (ζ : Ω) (p ^ 𝔐.R p) := hζ.map_of_injective (f := Units.coeHom Ω) Units.val_injective
  obtain ⟨e₀, he₀⟩ := WeilObj.genWeil_of_obj hW E H D l (KA l) (baseKA l) (Xo.XF c) Y.X _ Y.oF Y.t Y.j Y.m Ω y₀
    (p ^ 𝔐.R p) hN0 hFT0 ⟨ζ, hζΩ⟩
  obtain ⟨ew, hew⟩ := genWeil_move Y.t 𝔐.t 𝔐.f 𝔐.m 𝔐.ξ (y₀ ≫ Y.j) hξ.symm _ e₀ he₀
  let iK : Ω →+* AlgebraicClosure Ω := algebraMap Ω (AlgebraicClosure Ω)
  have hI : Nonempty (XR.TateIsoAt D 𝔐.t (spMap iK ≫ 𝔐.ξ)) := by
    let s₀ := pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s
    let β₀ : KA l →+* Ω := (Spec.preimage (y₀ ≫ s₀)).hom
    have h1 : spMap β₀ = y₀ ≫ s₀ := by
      simp only [β₀, spMap, CommRingCat.ofHom_hom, Spec.map_preimage]
    have hβ : (spMap iK ≫ y₀) ≫ s₀ = spMap (iK.comp β₀) := by
      rw [Category.assoc, WeilObj.spMap_comp_of, h1]
    obtain ⟨-, I₀, -, -, -⟩ := Y.oF.geom (AlgebraicClosure Ω) (spMap iK ≫ y₀) (iK.comp β₀) hβ
    obtain ⟨I₁, -, -⟩ := (XR.tateIsoAt_move E H D Y.X (Xo.XF c) Y.t Y.oF.t Y.j Y.m (AlgebraicClosure Ω)
      (spMap iK ≫ y₀) (spMap iK ≫ y₀ ≫ Y.j) (Category.assoc _ _ _).symm).2 I₀
    obtain ⟨I, -, -⟩ := (XR.tateIsoAt_move E H D Y.X 𝔐.X Y.t 𝔐.t 𝔐.f 𝔐.m (AlgebraicClosure Ω)
      (spMap iK ≫ 𝔐.ξ) (spMap iK ≫ y₀ ≫ Y.j) (by rw [Category.assoc, hξ])).1 I₁
    exact ⟨I⟩
  obtain ⟨I⟩ := hI
  obtain ⟨τ, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := torsion_of_tate H D 𝔐.t 𝔐.ξ _ hN0 ζ hζ (AlgebraicClosure Ω) iK I
    (𝔐.tors p hp) ew hew
  exact ⟨τ, ew, e, h1, h2, h3, hew, h4, h5, h6, h7, h8⟩
end GlobalTheory.CompanionTheory.Ar.HF
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option maxHeartbeats 1000000
theorem solution : Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (y₀ : Sp Ω ⟶ Xo.XF c) (p : ℕ) (ζ : Ωˣ), p ∈ S → 𝔐.ξ ≫ 𝔐.f = y₀ ≫ Y.j → IsPrimitiveRoot ζ (p ^ 𝔐.R p) → ∃ (τ : (Fin (D.p + D.q) → 𝓞 E) → (Over.mk 𝔐.ξ ⟶ 𝔐.t.G)) (ew : (Over.mk 𝔐.ξ ⟶ 𝔐.t.G) → (Over.mk 𝔐.ξ ⟶ 𝔐.t.G) → Ωˣ) (e : (Fin (D.p + D.q) → 𝓞 E) →+ (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ 𝔐.R p)), (∀ x x', τ (x + x') = τ x * τ x') ∧ (∀ (a : 𝓞 E) x, τ (a • x) = τ x ≫ 𝔐.t.act.act a) ∧ (∀ g, g ^ (p ^ 𝔐.R p) = 1 ↔ ∃ x, τ x = g) ∧ GenWeil 𝔐.t.G 𝔐.t.PP.L 𝔐.ξ (p ^ 𝔐.R p) ew ∧ (∀ x x', ew (τ x) (τ x') = ζ ^ (e x x').val) ∧ (∀ x, e x x = 0) ∧ (∀ (a : 𝓞 E) x x', e (a • x) x' = e x (RingOfIntegers.mapRingEquiv (HT.cmConj E) a • x')) ∧ (∀ φ : (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ 𝔐.R p), ∃ x, e x = φ) ∧ ∀ x, e x = 0 → ∃ x', x = (p ^ 𝔐.R p) • x' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HF.generic_torsion | exact GlobalTheory.CompanionTheory.Ar.HF.generic_torsion | (intros; apply GlobalTheory.CompanionTheory.Ar.HF.generic_torsion <;> assumption)
