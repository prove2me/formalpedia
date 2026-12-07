-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.WeilObj.genWeil_of_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:55:40.833344+00:00
-- url     : https://prove2.me/submissions/955f2089-b578-4eea-a5ec-bfee11686b73

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnitStatement
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_spMap_comp_of
import Theorems.hex_01.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_epi_spMap_field
import Theorems.hex_9b.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_exists_common_closed
import Theorems.hex_83.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_ef_dvd
import Theorems.hex_74.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_tors_finite
import Theorems.hex_b5.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_obj_tate_at
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_24.hex_31.Thm_GlobalTheory_T_weil_pairing_base_change_unit
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilObj
namespace GlobalTheory.CompanionTheory.Ar.WeilObj
theorem _root_.solution : Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B : Type) [CommRing B] (b : Base l B) (S X : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (t : SAB H X) (f : S ⟶ X) (_ : SABMap o.t t f) (Ω : Type) [Field Ω] [CharZero Ω] (ξ₀ : Sp Ω ⟶ S) (n : ℕ), 1 ≤ n → FullTorsion t.G (ξ₀ ≫ f) n → (∃ ζ : Ω, IsPrimitiveRoot ζ n) → ∃ e, GenWeil t.G t.PP.L (ξ₀ ≫ f) n e := by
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
