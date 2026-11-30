-- Prove2me | solution 1 for GlobalTheory.LiftAut.lift_of_unique_of_similitude
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:21.035832+00:00
-- url     : https://prove2.me/submissions/eb12dcd2-3af0-4197-ab21-c1b9f139c548

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftOfUniqueOfSimilitude
import Theorems.hex_60.hex_da.Thm_GlobalTheory_LiftAut_eta_congr
import Theorems.hex_5d.hex_e4.Thm_GlobalTheory_LiftAut_etaA_congr
import Theorems.hex_77.hex_29.Thm_GlobalTheory_LiftAut_eta_zero
import Theorems.hex_4e.hex_2b.Thm_GlobalTheory_LiftAut_etaA_nsmul
import Theorems.hex_c3.hex_98.Thm_GlobalTheory_LiftAut_mem_of_eta_eq_one
import Theorems.hex_06.hex_85.Thm_GlobalTheory_LiftAut_exists_levAut
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_ObjMaps_exists_sab_cancel
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_ObjMaps_exists_sab_id
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_a9.hex_9e.Thm_GlobalTheory_exists_obj_twist_by_similitude
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
namespace GlobalTheory.LiftAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section
variable {l : Level H} {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
private theorem exists_sabMap_phi_eq_of_eq {S S' : Scheme.{0}} {t' : SAB H S'} {t : SAB H S} {f g : S' ⟶ S}
    (e : f = g) (m : SABMap t' t f) : ∃ m' : SABMap t' t g, m'.φ = m.φ := by
  subst e
  exact ⟨m, rfl⟩
private theorem exists_inverse_sabMap_id {S : Scheme.{0}} {t t' : SAB H S} (m : SABMap t' t (𝟙 S)) :
    ∃ m₁ : SABMap t t' (𝟙 S), m.φ ≫ m₁.φ = 𝟙 _ ∧ m₁.φ ≫ m.φ = 𝟙 _ := by
  obtain ⟨i, hi⟩ := GlobalTheory.ObjMaps.exists_sab_id t
  obtain ⟨i', hi'⟩ := exists_sabMap_phi_eq_of_eq (Category.id_comp (𝟙 S)).symm i
  obtain ⟨m₁, hm₁⟩ := GlobalTheory.ObjMaps.exists_sab_cancel m i'
  obtain ⟨j, hj⟩ := GlobalTheory.ObjMaps.exists_sab_id t'
  obtain ⟨j', hj'⟩ := exists_sabMap_phi_eq_of_eq (Category.id_comp (𝟙 S)).symm j
  obtain ⟨m₃, hm₃⟩ := GlobalTheory.ObjMaps.exists_sab_cancel m₁ j'
  have e1 : m₁.φ ≫ m.φ = 𝟙 _ := by rw [← hm₁, hi', hi]
  have e2 : m₃.φ ≫ m₁.φ = 𝟙 _ := by rw [← hm₃, hj', hj]
  have e3 : m.φ = m₃.φ := by
    calc m.φ = (m₃.φ ≫ m₁.φ) ≫ m.φ := by rw [e2, Category.id_comp]
      _ = m₃.φ := by rw [Category.assoc, e1, Category.comp_id]
  exact ⟨m₁, by rw [e3, e2], e1⟩
private theorem etaA_pow_A' (o : Obj D l b s) (a : D.La) : o.etaA a ^ l.A = o.etaA 0 := by
  rw [← etaA_nsmul]
  exact etaA_congr o ⟨a, sub_zero _⟩
end
end GlobalTheory.LiftAut
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.LiftAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LiftAut
theorem _root_.solution (hU : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l₀ l : Level H) (Xo : Moduli D l₀) (B : Type) [CommRing B] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (r r' : S ⟶ Xo.X) (ν : SABMap o.t Xo.univ.t r) (ν' : SABMap o.t Xo.univ.t r'), IsReduced S → r ≫ Xo.s = r' ≫ Xo.s → LevComp o Xo.univ r ν → LevComp o Xo.univ r' ν' → r = r' ∧ ν.φ = ν'.φ)
    (hS : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (A : ℕ) (g : D.La →ₗ[𝓞 E] D.La), 1 ≤ D.p + D.q → 0 < A → A.Coprime l.M → (∀ x, g x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) → ∃ ω : Sim D, (∀ x, ω.f l.M x - g x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) ∧ (∀ x, D.ModN A (ω.f A x - x)) ∧ (A : ℤ) ∣ ω.ν A - 1) :
    Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l), 1 ≤ D.p + D.q → ∀ (l₀ l₁ : Level H) (r : (Xo l₁).X ⟶ (Xo l₀).X) (ν : SABMap (Xo l₁).univ.t (Xo l₀).univ.t r) (r₀ : (Xo l₀).X ≅ (Xo l₀).X) (ν₀ : SABMap (Xo l₀).univ.t (Xo l₀).univ.t r₀.hom) (g : D.La →ₗ[𝓞 E] D.La), l₀.A = 1 → l₁.M = l₀.M → l₁.Mb = l₀.Mb → l₁.A.Coprime l₁.M → LevComp (Xo l₁).univ (Xo l₀).univ r ν → (∃ k : KA l₀ →+* KA l₁, IsInc (KA l₀).val.toRingHom (KA l₁).val.toRingHom k ∧ r ≫ (Xo l₀).s = (Xo l₁).s ≫ spMap k) → r₀.hom ≫ (Xo l₀).s = (Xo l₀).s → (∀ x, ((Xo l₀).univ.eta (g x)).left ≫ ν₀.φ = r₀.hom ≫ ((Xo l₀).univ.eta x).left) → ∃ (r₁ : (Xo l₁).X ≅ (Xo l₁).X) (ν₁ : SABMap (Xo l₁).univ.t (Xo l₁).univ.t r₁.hom), r₁.hom ≫ (Xo l₁).s = (Xo l₁).s ∧ r₁.hom ≫ r = r ≫ r₀.hom ∧ ν₁.φ ≫ ν.φ = ν.φ ≫ ν₀.φ ∧ ∀ x, ((Xo l₁).univ.etaA x).left ≫ ν₁.φ = r₁.hom ≫ ((Xo l₁).univ.etaA x).left := by
  intro hL1 hL2 hL3 E _ _ _ H D Xo hpq l₀ l₁ r ν r₀ ν₀ g hA0 hM hMb hcop hlev hk hr₀ hg
  obtain ⟨kk, -, hks⟩ := hk
  have hred : ∀ l : Level H, IsReduced (Xo l).X := fun l =>
    (GlobalTheory.isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ (Xo l).X (Xo l).s (Xo l).smooth.smooth).1
  rcases isEmpty_or_nonempty (Xo l₀).X with h0 | h0
  · have h1 : IsEmpty (Xo l₁).X := ⟨fun x => h0.false (r.base x)⟩
    have hG : IsEmpty (Xo l₁).univ.t.G.left := ⟨fun x => h1.false ((Xo l₁).univ.t.G.hom.base x)⟩
    obtain ⟨i, hi⟩ := GlobalTheory.ObjMaps.exists_sab_id (Xo l₁).univ.t
    refine ⟨Iso.refl _, i, Category.id_comp _, isInitialOfIsEmpty.hom_ext _ _,
      isInitialOfIsEmpty.hom_ext _ _, fun x => ?_⟩
    rw [hi, Iso.refl_hom, Category.comp_id, Category.id_comp]
  have hM0 : 0 < l₀.M := by have := l₀.three_le; omega
  have hdM : l₁.M / l₀.M = 1 := by rw [hM]; exact Nat.div_self hM0
  have hdA : l₁.A / l₀.A = l₁.A := by rw [hA0, Nat.div_one]
  rw [LevComp, hdM, hdA] at hlev

  have hA0one : ∀ a, (Xo l₀).univ.etaA a = (Xo l₀).univ.eta 0 := by
    intro a
    have e := (Xo l₀).univ.etaA_ker a
    rw [hA0, one_smul] at e
    rw [e, eta_zero]

  have hgmem : ∀ x, g x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro x hx
    apply mem_of_eta_eq_one (Xo l₀).univ
    have e1 : (Xo l₀).univ.eta (g x) = (Xo l₀).univ.eta (g 0) := by
      rw [map_zero, eta_zero]
      exact (Xo l₀).univ.eta_ker _ hx
    have e2 : r₀.hom ≫ ((Xo l₀).univ.eta x).left = r₀.hom ≫ ((Xo l₀).univ.eta 0).left := by
      rw [← hg x, ← hg 0, e1]
    rw [← eta_zero (Xo l₀).univ]
    exact Over.OverMorphism.ext ((cancel_epi r₀.hom).1 e2)
  have hcop' : l₁.A.Coprime l₀.M := by rw [← hM]; exact hcop
  obtain ⟨ω, hωM, hωA, hων⟩ := hS E H D l₀ l₁.A g hpq l₁.A_pos hcop' hgmem
  obtain ⟨ρ, hρs, ν₁, hρe, hρA⟩ := exists_levAut (Xo l₁) hpq ω hων
  obtain ⟨o', m0, he, heA⟩ := GlobalTheory.exists_obj_twist_by_similitude GlobalTheory.SimAlg.sim_group E H D l₁ _ (baseKA l₁)
    (Xo l₁).X (Xo l₁).s (Xo l₁).univ ω hpq hων
  obtain ⟨m1, -, hinv'⟩ := exists_inverse_sabMap_id m0
  obtain ⟨a1, ha1⟩ := GlobalTheory.ObjMaps.exists_sab_comp ν ν₁
  obtain ⟨b1, hb1⟩ := GlobalTheory.ObjMaps.exists_sab_comp a1 m0
  obtain ⟨c1, hc1⟩ := exists_sabMap_phi_eq_of_eq (Category.id_comp _) b1
  obtain ⟨a2, ha2⟩ := GlobalTheory.ObjMaps.exists_sab_comp ν₀ ν
  obtain ⟨b2, hb2⟩ := GlobalTheory.ObjMaps.exists_sab_comp a2 m0
  obtain ⟨c2, hc2⟩ := exists_sabMap_phi_eq_of_eq (Category.id_comp _) b2
  have hρA0 := hρA 0
  rw [map_zero] at hρA0
  have heA0 := heA 0
  rw [map_zero] at heA0
  have hpw1 := etaA_pow_A' (Xo l₁).univ 0
  have hs12 : (ρ.hom ≫ r) ≫ (Xo l₀).s = (r ≫ r₀.hom) ≫ (Xo l₀).s := by
    rw [Category.assoc, Category.assoc, hr₀, hks, ← Category.assoc, hρs]
  have lev1 : LevComp o' (Xo l₀).univ (ρ.hom ≫ r) c1 := by
    rw [LevComp, hdM, hdA]
    refine ⟨fun a => ?_, fun a => ?_⟩
    · calc (o'.eta a ^ 1).left ≫ c1.φ
          = ((o'.eta a).left ≫ m0.φ) ≫ ν₁.φ ≫ ν.φ := by rw [hc1, hb1, ha1, _root_.pow_one, Category.assoc]
        _ = ρ.hom ≫ ((Xo l₁).univ.eta a ^ 1).left ≫ ν.φ := by
          rw [he a, ← Category.assoc, hρe a, Category.assoc, _root_.pow_one]
        _ = (ρ.hom ≫ r) ≫ ((Xo l₀).univ.eta a).left := by rw [hlev.1 a, Category.assoc]
    · calc (o'.etaA a ^ l₁.A).left ≫ c1.φ
          = ((o'.etaA 0).left ≫ m0.φ) ≫ ν₁.φ ≫ ν.φ := by
            rw [hc1, hb1, ha1, etaA_pow_A', Category.assoc]
        _ = ρ.hom ≫ ((Xo l₁).univ.etaA 0 ^ l₁.A).left ≫ ν.φ := by
          rw [heA0, ← Category.assoc, hρA0, Category.assoc, hpw1]
        _ = (ρ.hom ≫ r) ≫ ((Xo l₀).univ.etaA a).left := by
          rw [hlev.2 0, hA0one, hA0one, Category.assoc]
  have lev2 : LevComp o' (Xo l₀).univ (r ≫ r₀.hom) c2 := by
    rw [LevComp, hdM, hdA]
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have hmem : ω.f l₁.M a - g a ∈ l₁.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
        rw [hM, hMb]; exact hωM a
      calc (o'.eta a ^ 1).left ≫ c2.φ
          = ((o'.eta a).left ≫ m0.φ) ≫ ν.φ ≫ ν₀.φ := by rw [hc2, hb2, ha2, _root_.pow_one, Category.assoc]
        _ = ((Xo l₁).univ.eta (g a) ^ 1).left ≫ ν.φ ≫ ν₀.φ := by
          rw [he a, eta_congr (Xo l₁).univ hmem, _root_.pow_one]
        _ = (r ≫ r₀.hom) ≫ ((Xo l₀).univ.eta a).left := by
          rw [← Category.assoc, hlev.1 (g a), Category.assoc, hg a, Category.assoc]
    · calc (o'.etaA a ^ l₁.A).left ≫ c2.φ
          = ((o'.etaA 0).left ≫ m0.φ) ≫ ν.φ ≫ ν₀.φ := by
            rw [hc2, hb2, ha2, etaA_pow_A', Category.assoc]
        _ = (((Xo l₁).univ.etaA 0 ^ l₁.A).left ≫ ν.φ) ≫ ν₀.φ := by
          rw [heA0, hpw1, Category.assoc]
        _ = r ≫ ((Xo l₀).univ.eta (g 0)).left ≫ ν₀.φ := by
          rw [hlev.2 0, hA0one, map_zero, Category.assoc]
        _ = (r ≫ r₀.hom) ≫ ((Xo l₀).univ.etaA a).left := by
          rw [hg 0, hA0one, Category.assoc]
  obtain ⟨hr, hφ⟩ := hU hL1 hL2 hL3 E H D l₀ l₁ (Xo l₀) _ (baseKA l₁) (Xo l₁).X (Xo l₁).s o' _ _ c1 c2
    (hred l₁) hs12 lev1 lev2
  have hφ' : ν₁.φ ≫ ν.φ = ν.φ ≫ ν₀.φ := by
    calc ν₁.φ ≫ ν.φ = (m1.φ ≫ m0.φ) ≫ ν₁.φ ≫ ν.φ := by rw [hinv', Category.id_comp]
      _ = m1.φ ≫ c1.φ := by rw [hc1, hb1, ha1, Category.assoc]
      _ = m1.φ ≫ c2.φ := by rw [hφ]
      _ = ν.φ ≫ ν₀.φ := by rw [hc2, hb2, ha2, ← Category.assoc, hinv', Category.id_comp]
  refine ⟨ρ, ν₁, hρs, hr, hφ', fun x => ?_⟩
  have e := hρA x
  rwa [etaA_congr (Xo l₁).univ (hωA x)] at e
end GlobalTheory.LiftAut
