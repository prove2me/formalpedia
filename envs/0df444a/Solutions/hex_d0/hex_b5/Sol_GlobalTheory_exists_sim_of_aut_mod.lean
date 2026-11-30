-- Prove2me | solution 1 for GlobalTheory.exists_sim_of_aut_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:44:07.467153+00:00
-- url     : https://prove2.me/submissions/fe76bd92-8545-4244-a4c3-0703042e8a5c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SimMb_mem_of_modN
import Theorems.hex_c6.hex_b9.Thm_GlobalTheory_SimMb_exists_left_inv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_3e.hex_f1.Thm_GlobalTheory_SimAlg_dvd_mult_tower
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_SimAlg_exists_form_eq_one
import Theorems.hex_ca.hex_b5.Thm_GlobalTheory_SimAlg_modN_neg
import Theorems.hex_08.hex_40.Thm_GlobalTheory_SimAlg_modN_of_mul
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_SimLift_form_skew
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_SimLift_modN_trans
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_ed.hex_66.Thm_GlobalTheory_exists_sim_lift
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
namespace GlobalTheory.SimMb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) (l : Level H)
end GlobalTheory.SimMb
namespace GlobalTheory
open SimMb
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct Pointwise in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H)
  (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) in
private theorem conjO_conjO_unimodular_class_representatives (a : 𝓞 E) : H.bar (H.bar a) = a := by
  apply RingOfIntegers.coe_injective
  show ((H.bar (H.bar a) : 𝓞 E) : E) = (a : E)
  rw [H.bar_eq, H.bar_eq]
  simp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct Pointwise in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H)
  (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) in
private theorem exists_mul_eq_level_mul_of_mem_Mb {α β : 𝓞 E} (hα : α ∈ l.Mb)
    (hβ : β ∈ Ideal.map (H.bar : 𝓞 E →+* 𝓞 E) l.Mb) : ∃ c : 𝓞 E, α * β = (l.M : 𝓞 E) * c := by
  have h1 : α * β ∈ l.Mb * Ideal.map (H.bar : 𝓞 E →+* 𝓞 E) l.Mb := Ideal.mul_mem_mul hα hβ
  rw [l.prod, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  exact ⟨c, hc⟩
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct Pointwise in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H)
  (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) in
private theorem exists_smul_eq_level_smul_of_mem_map_bar_Mb {β : 𝓞 E} (hβ : β ∈ Ideal.map (H.bar : 𝓞 E →+* 𝓞 E) l.Mb)
    {y : D.La} (hy : y ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) :
    ∃ z : D.La, β • y = ((l.M : ℕ) : 𝓞 E) • z := by
  refine Submodule.smul_induction_on
    (p := fun y => ∃ z : D.La, β • y = ((l.M : ℕ) : 𝓞 E) • z) hy ?_ ?_
  · intro m hm n _
    obtain ⟨c, hc⟩ := exists_mul_eq_level_mul_of_mem_Mb l hm hβ
    refine ⟨c • n, ?_⟩
    rw [smul_smul, mul_comm β m, hc, mul_smul]
  · intro y₁ y₂ h₁ h₂
    obtain ⟨z₁, hz₁⟩ := h₁
    obtain ⟨z₂, hz₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [smul_add, hz₁, hz₂, smul_add]⟩
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct Pointwise in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H)
  (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) in
private theorem level_dvd_EF_level_smul (x z : D.La) :
    (l.M : ℤ) ∣ D.EF x (((l.M : ℕ) : 𝓞 E) • z) := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]
  exact Dvd.intro _ rfl
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField in
open scoped CategoryTheory.Obj TensorProduct Pointwise in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H)
  (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) in
private theorem level_dvd_EF_mul_smul_of_mem_Mb {α β : 𝓞 E} (hα : α ∈ l.Mb)
    (hβ : β ∈ Ideal.map (H.bar : 𝓞 E →+* 𝓞 E) l.Mb) (x y : D.La) :
    (l.M : ℤ) ∣ D.EF x ((α * β) • y) := by
  obtain ⟨c, hc⟩ := exists_mul_eq_level_mul_of_mem_Mb l hα hβ
  rw [hc, mul_smul]
  exact level_dvd_EF_level_smul D l x _
end GlobalTheory
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory
open SimMb
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] (H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (A : ℕ)
    (g : D.La →ₗ[NumberField.RingOfIntegers E] D.La), 1 ≤ D.p + D.q → 0 < A → A.Coprime l.M →
    (∀ x, g x ∈ l.Mb • (⊤ : Submodule (NumberField.RingOfIntegers E) D.La) →
      x ∈ l.Mb • (⊤ : Submodule (NumberField.RingOfIntegers E) D.La)) →
    ∃ ω : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sim D, (∀ x, ω.f l.M x - g x ∈ l.Mb • (⊤ : Submodule (NumberField.RingOfIntegers E) D.La)) ∧
      (∀ x, D.ModN A (ω.f A x - x)) ∧ (A : ℤ) ∣ ω.ν A - 1 := by
  intro E _ _ _ H D l A g hpq hA hcop hg
  set P := l.Mb • (⊤ : Submodule (NumberField.RingOfIntegers E) D.La) with hP
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨h, hh⟩ := _root_.GlobalTheory.SimMb.exists_left_inv D l g hg
  obtain ⟨u, hu⟩ := _root_.GlobalTheory.SimLift.exists_rep D (fun a b => D.EF a (h b))
    (fun a a' b => by simp) (fun a b b' => by simp) (fun c a b => by simp [D.adj, map_smul])
  have h1 : (1 : NumberField.RingOfIntegers E) ∈ l.Mb ⊔ Ideal.map
      (H.bar : NumberField.RingOfIntegers E →+* NumberField.RingOfIntegers E) l.Mb := by
    rw [l.coprime]
    exact Submodule.mem_top
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.1 h1
  have hbe : H.bar e ∈ Ideal.map
      (H.bar : NumberField.RingOfIntegers E →+* NumberField.RingOfIntegers E) l.Mb :=
    Ideal.mem_map_of_mem _ he
  have hbe' : H.bar e' ∈ l.Mb := by
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_of_equiv H.bar e').1 he'
    rw [conjO_conjO_unimodular_class_representatives]
    exact hy
  set f1 : D.La →ₗ[NumberField.RingOfIntegers E] D.La := e' • g + e • u with hf1

  have hcross : ∀ a b, (l.M : ℤ) ∣ D.EF (e • u a) (e' • g b) - D.EF (e • a) (e' • b) := by
    intro a b
    rw [D.adj, D.adj, hu, smul_smul, smul_smul, map_smul]
    obtain ⟨z, hz⟩ := exists_smul_eq_level_smul_of_mem_map_bar_Mb D l hbe (hh b)
    have : (H.bar e * e') • h (g b) = (H.bar e * e') • b + e' • (((l.M : ℕ) : NumberField.RingOfIntegers E) • z) := by
      rw [← hz, smul_smul, mul_comm e' (H.bar e), ← smul_add, add_sub_cancel]
    rw [this, map_add, add_sub_cancel_left]
    rw [smul_comm]
    exact level_dvd_EF_level_smul D l _ _
  have hF : ∀ a b, (l.M : ℤ) ∣ D.EF (f1 a) (f1 b) - D.EF a b := by
    intro a b
    have ha : a = e • a + e' • a := by rw [← add_smul, hee, one_smul]
    have hb : b = e • b + e' • b := by rw [← add_smul, hee, one_smul]
    have hgg : (l.M : ℤ) ∣ D.EF (e' • g a) (e' • g b) := by
      rw [D.adj, smul_smul]
      exact level_dvd_EF_mul_smul_of_mem_Mb D l hbe' he' _ _
    have huu : (l.M : ℤ) ∣ D.EF (e • u a) (e • u b) := by
      rw [D.adj, smul_smul, mul_comm]
      exact level_dvd_EF_mul_smul_of_mem_Mb D l he hbe _ _
    have hee1 : (l.M : ℤ) ∣ D.EF (e • a) (e • b) := by
      rw [D.adj, smul_smul, mul_comm]
      exact level_dvd_EF_mul_smul_of_mem_Mb D l he hbe _ _
    have hee2 : (l.M : ℤ) ∣ D.EF (e' • a) (e' • b) := by
      rw [D.adj, smul_smul]
      exact level_dvd_EF_mul_smul_of_mem_Mb D l hbe' he' _ _
    have hca := hcross a b
    have hcb := hcross b a
    rw [_root_.GlobalTheory.SimLift.form_skew D (e • u b), _root_.GlobalTheory.SimLift.form_skew D (e • b)] at hcb
    have hexp : D.EF (f1 a) (f1 b) - D.EF a b =
        D.EF (e' • g a) (e' • g b) + D.EF (e • u a) (e • u b) - D.EF (e • a) (e • b)
          - D.EF (e' • a) (e' • b) + (D.EF (e • u a) (e' • g b) - D.EF (e • a) (e' • b))
          - (-D.EF (e' • g a) (e • u b) - -D.EF (e' • a) (e • b)) := by
      have hab : D.EF a b = D.EF (e • a + e' • a) (e • b + e' • b) := by rw [← ha, ← hb]
      rw [hab]
      simp only [hf1, LinearMap.add_apply, LinearMap.smul_apply, map_add, LinearMap.add_apply]
      ring
    rw [hexp]
    exact dvd_sub (dvd_add (dvd_sub (dvd_sub (dvd_add hgg huu) hee1) hee2) hca) hcb
  obtain ⟨t, s, hst⟩ := (Nat.isCoprime_iff_coprime.2 hcop : IsCoprime (A : ℤ) (l.M : ℤ))
  set f0 : D.La →ₗ[NumberField.RingOfIntegers E] D.La :=
    (s * l.M) • LinearMap.id + (t * A) • f1 with hf0
  have hform : ∀ a b, ((l.M * A : ℕ) : ℤ) ∣ D.EF (f0 a) (f0 b) - 1 * D.EF a b := by
    intro a b
    obtain ⟨k, hk⟩ := hF a b
    refine ⟨s * t * (D.EF a (f1 b) + D.EF (f1 a) b - 2 * D.EF a b) + t ^ 2 * A * k, ?_⟩
    simp only [hf0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
      map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (t ^ 2 * (A : ℤ) ^ 2) * hk + D.EF a b * (t * A + s * l.M + 1) * hst
  obtain ⟨ω, hω, hν⟩ := _root_.GlobalTheory.exists_sim_lift E H D (l.M * A) f0 1
    (Nat.mul_pos hM hA) isCoprime_one_left hform
  refine ⟨ω, fun x => ?_, fun x => ?_, ?_⟩
  · have k1 : D.ModN l.M (ω.f (l.M * A) x - ω.f l.M x) := ω.tower l.M A hM hA x
    have k2 : D.ModN l.M (ω.f (l.M * A) x - f0 x) := _root_.GlobalTheory.SimAlg.modN_of_mul (hω x)
    have k3 : D.ModN l.M (f0 x - f1 x) := by
      refine ⟨s • (x - f1 x), ?_⟩
      rw [← Nat.cast_smul_eq_nsmul ℤ]
      simp only [hf0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      linear_combination (norm := module) hst • f1 x
    have k4 : f1 x - g x ∈ P := by
      have : f1 x - g x = e • (u x - g x) := by
        simp only [hf1, LinearMap.add_apply, LinearMap.smul_apply]
        linear_combination (norm := module) hee • g x
      rw [this, hP]
      exact Submodule.smul_mem_smul he Submodule.mem_top
    have : ω.f l.M x - g x = (ω.f (l.M * A) x - f0 x) - (ω.f (l.M * A) x - ω.f l.M x)
        + (f0 x - f1 x) + (f1 x - g x) := by abel
    rw [this]
    exact P.add_mem (P.add_mem (P.sub_mem (_root_.GlobalTheory.SimMb.mem_of_modN D l k2)
      (_root_.GlobalTheory.SimMb.mem_of_modN D l k1)) (_root_.GlobalTheory.SimMb.mem_of_modN D l k3)) k4
  · have k1 : D.ModN A (ω.f (A * l.M) x - ω.f A x) := ω.tower A l.M hA hM x
    have k2 : D.ModN A (ω.f (A * l.M) x - f0 x) := by
      have k := hω x
      rw [mul_comm] at k
      exact _root_.GlobalTheory.SimAlg.modN_of_mul k
    have k3 : D.ModN A (f0 x - x) := by
      refine ⟨t • (f1 x - x), ?_⟩
      rw [← Nat.cast_smul_eq_nsmul ℤ]
      simp only [hf0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      linear_combination (norm := module) hst • x
    have k1' := _root_.GlobalTheory.SimAlg.modN_neg k1
    rw [neg_sub] at k1'
    exact _root_.GlobalTheory.SimLift.modN_trans D k1' (_root_.GlobalTheory.SimLift.modN_trans D k2 k3)
  · obtain ⟨a0, b0, hab⟩ := _root_.GlobalTheory.SimAlg.exists_form_eq_one hpq
    have d1 : (A : ℤ) ∣ ω.ν (A * l.M) - ω.ν A := _root_.GlobalTheory.SimAlg.dvd_mult_tower ω hA hM hab
    rw [mul_comm] at d1
    have d2 : (A : ℤ) ∣ ω.ν (l.M * A) - 1 :=
      Dvd.dvd.trans (by push_cast; exact Dvd.intro_left _ rfl) hν
    have : ω.ν A - 1 = (ω.ν (l.M * A) - 1) - (ω.ν (l.M * A) - ω.ν A) := by ring
    rw [this]
    exact dvd_sub d2 d1
end _root_.GlobalTheory
end GlobalTheory
