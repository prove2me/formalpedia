-- Prove2me | solution 1 for GlobalTheory.LevCover.exists_levStr_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:38:46.353168+00:00
-- url     : https://prove2.me/submissions/19c5beaf-11e6-406c-b363-511072a4fc57

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_fe.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsInducedLocus
import Theorems.hex_ab.hex_08.Thm_GlobalTheory_LevCover_exists_pair
import Theorems.hex_2b.hex_84.Thm_GlobalTheory_LevCover_exists_induced_locus
import Theorems.hex_6c.hex_40.Thm_GlobalTheory_LevCover_add_map_idem
import Theorems.hex_92.hex_1e.Thm_GlobalTheory_FinEt_exists_algClosed_point
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_LevCover_RepTors_clopenCond
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_8f.hex_76.Thm_GlobalTheory_LevCover_add_map_nsmul
import Theorems.hex_b1.hex_c9.Thm_GlobalTheory_LevCover_ev_pow_div
import Theorems.hex_ae.hex_40.Thm_GlobalTheory_LevCover_exists_adjust
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_LevCover_exists_idem
import Theorems.hex_5f.hex_fe.Thm_GlobalTheory_LevCover_exists_spMap
import Theorems.hex_ee.hex_75.Thm_GlobalTheory_LevCover_exists_sub
import Theorems.hex_12.hex_4f.Thm_GlobalTheory_LevCover_modN_smul_Mb
import Theorems.hex_3e.hex_39.Thm_GlobalTheory_LevCover_modN_smul_Mc
import Theorems.hex_0a.hex_3f.Thm_GlobalTheory_LevCover_nsmul_M_mem
import Theorems.hex_79.hex_f0.Thm_GlobalTheory_LevCover_range_subset_of_geom
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_f0.hex_82.Thm_GlobalTheory_tateIso_ev_pow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LevelTwist.twist_ev



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {S : Scheme.{0}}
variable {l : Level H}
namespace GlobalTheory.LevCover
theorem _root_.solution {B : Type} [Field B] {b : Base l B} {s : S ⟶ Sp B} (o : Obj D l b s) (l₂ : Level H)
    (b₂ : Base l₂ B) (hl : l.Dvd l₂) (hζ : b.ζ = b₂.ζ ^ (l₂.A / l.A))
    (hν : ∀ (g : Sim D) (n m : ℕ), 0 < n → 0 < m → (n : ℤ) ∣ g.ν (n * m) - g.ν n ∧ IsCoprime (g.ν n) (n : ℤ))
    (hL : ∀ (N : ℕ) (f : D.La →ₗ[𝓞 E] D.La) (ν : ℤ), 0 < N → IsCoprime ν (N : ℤ) →
      (∀ a b, (N : ℤ) ∣ D.EF (f a) (f b) - ν * D.EF a b) →
      ∃ g : Sim D, (∀ a, D.ModN N (g.f N a - f a)) ∧ (N : ℤ) ∣ g.ν N - ν)
    (hM : ∀ (l : Level H) (N : ℕ) (ν : ℤ), 0 < N → IsCoprime ν (N : ℤ) → (l.A : ℤ) ∣ ν - 1 →
      ∃ g : Sim D, (N : ℤ) ∣ g.ν N - ν ∧
      (l.A : ℤ) ∣ g.ν l.A - 1 ∧ (∀ a, g.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) ∧
      ∀ a, D.ModN l.A (g.f l.A a - a))
    (hT : ∀ n : ℕ, 0 < n → ∃ (Z : Over S) (et : D.La → (Z ⟶ o.t.G)), RepTors o.t.G n D.La Z et)
    (hW : ∀ (N : ℕ), 0 < N → ∀ (T : Over S) (x y : T ⟶ o.t.G) (c : Γ(T.left, ⊤)ˣ), IsUnit (N : Γ(T.left, ⊤)) →
      x ^ N = 1 → y ^ N = 1 → c ^ N = 1 → ClopenCond T fun _ h =>
        Out.WeilIs o.t.G o.t.PP.L N (h ≫ x) (h ≫ y) (Units.map (h.left.appTop).hom.toMonoidHom c)) :
    ∃ (V : Over S) (χ θ : D.La → (V ⟶ o.t.G)), IsFinite V.hom ∧ Etale V.hom ∧ Surjective V.hom ∧
      LevStr o b₂ V χ θ ∧
      (∀ (T : Over S) (u u' : T ⟶ V), (∀ a, u ≫ χ a = u' ≫ χ a) → (∀ a, u ≫ θ a = u' ≫ θ a) → u = u') ∧
      ∀ (T : Over S) (χ' θ' : D.La → (T ⟶ o.t.G)), LevStr o b₂ T χ' θ' →
        ∃ h : T ⟶ V, (∀ a, h ≫ χ a = χ' a) ∧ ∀ a, h ≫ θ a = θ' a := by
  obtain ⟨hMM, hb, hAA⟩ := hl
  obtain ⟨e, he, he'⟩ := exists_idem l₂
  obtain ⟨Z₁, e₁, R₁⟩ := hT _ (M_pos l₂)
  obtain ⟨Z₂, e₂, R₂⟩ := hT _ l₂.A_pos
  obtain ⟨Z, χ, θ, _, _, a1, p1, a2, p2, hext, hex⟩ := exists_pair R₁ R₂
  obtain ⟨U, hU, HU⟩ := exists_induced_locus o l₂ b₂ hν hL hM hT hW he χ θ hext hex
  have q1 : ∀ a, o.eta a ^ l₂.M = 1 := fun a => by
    rw [← Nat.mul_div_cancel' hMM, pow_mul, ← add_map_nsmul o.eta_add, o.eta_ker _ (nsmul_M_mem l a), one_pow]
  have q2 : ∀ a, o.etaA a ^ l₂.A = 1 := fun a => by
    rw [← Nat.mul_div_cancel' hAA, pow_mul, ← add_map_nsmul o.etaA_add, o.etaA_ker, one_pow]
  have c1 := R₁.clopenCond (fun a => χ (e • a)) χ (fun a c => by rw [smul_add, a1]) (fun a => p1 _) a1 p1
  have c2 := R₁.clopenCond (fun a => χ a ^ (l₂.M / l.M)) (fun a => toUnit Z ≫ o.eta a)
    (fun a c => by rw [a1, mul_pow]) (fun a => by rw [pow_right_comm, p1, one_pow])
    (fun a c => by rw [o.eta_add, MonObj.comp_mul]) (fun a => by rw [← MonObj.comp_pow, q1, MonObj.comp_one])
  have c3 := R₂.clopenCond (fun a => θ a ^ (l₂.A / l.A)) (fun a => toUnit Z ≫ o.etaA a)
    (fun a c => by rw [a2, mul_pow]) (fun a => by rw [pow_right_comm, p2, one_pow])
    (fun a c => by rw [o.etaA_add, MonObj.comp_mul]) (fun a => by rw [← MonObj.comp_pow, q2, MonObj.comp_one])
  obtain ⟨U', hU', HU'⟩ := c1.and (c2.and c3)
  obtain ⟨V, i, hV1, hV2, hi, Hi⟩ := exists_sub (U ⊓ U') (hU.inter hU')
  have hir : Set.range i.left ⊆ (U : Set Z.left) ∩ U' := (Hi V i).2 ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨i1, i2, i3⟩ := (HU' V i).2 (hir.trans Set.inter_subset_right)
  have ia : ∀ a c, i ≫ χ (a + c) = i ≫ χ a * i ≫ χ c := fun a c => by rw [a1, MonObj.comp_mul]
  have univ : ∀ (T : Over S) (χ' θ' : D.La → (T ⟶ o.t.G)), LevStr o b₂ T χ' θ' →
      ∃ h : T ⟶ V, (∀ a, h ≫ i ≫ χ a = χ' a) ∧ ∀ a, h ≫ i ≫ θ a = θ' a := by
    intro T χ' θ' h
    obtain ⟨z, z1, z2⟩ := hex T χ' θ' h.add
      (fun a => by rw [← add_map_nsmul h.add, h.ker _ (nsmul_M_mem l₂ a)]) h.addA
      (fun a => by rw [← add_map_nsmul h.addA, h.kerA])
    obtain ⟨w, rfl⟩ := (Hi T z).1 (Set.subset_inter
      (range_subset_of_geom z U fun k _ _ x y => by
        obtain ⟨β, hβ⟩ := exists_spMap (x ≫ s)
        obtain ⟨I, h1, h2, h3⟩ := h.geom k x β hβ y
        refine (HU k x β hβ _).2 ⟨I, h1, fun a => by rw [Category.assoc, z2, h2], fun a => ?_⟩
        rw [Category.assoc, z1, ← h3 _ (Submodule.smul_mem_smul he Submodule.mem_top),
          add_map_idem he' h.add h.ker])
      ((HU' T z).1 ⟨fun a => by rw [z1, z1, add_map_idem he' h.add h.ker],
        fun a => by rw [MonObj.comp_pow, z1, h.low, comp_toUnit_assoc],
        fun a => by rw [MonObj.comp_pow, z2, h.lowA, comp_toUnit_assoc]⟩))
    exact ⟨w, fun a => by rw [← z1, Category.assoc], fun a => by rw [← z2, Category.assoc]⟩
  refine ⟨V, fun a => i ≫ χ a, fun a => i ≫ θ a, hV1, hV2, ⟨fun pt => ?_⟩, ⟨ia, fun a ha => ?_, fun a c => ?_,
    fun a => ?_, fun a => ?_, fun a => ?_, fun k _ _ x β hx y => ?_⟩, fun T u u' h h' => ?_, univ⟩
  · obtain ⟨k, _, _, x, hx⟩ := FinEt.exists_algClosed_point S pt
    obtain ⟨β, hβ⟩ := exists_spMap (x ≫ s)
    obtain ⟨-, I, h1, h2, h3⟩ := o.geom k x β hβ
    have hprim : IsPrimitiveRoot (β b₂.ζ) l₂.A := b₂.ζ_prim.map_of_injective β.injective
    obtain ⟨I', g1, g2, g3⟩ := exists_adjust hν l l₂.A (hM l l₂.A) I l₂.A_pos hAA
      (ξ := (hprim.isUnit l₂.A_pos.ne').unit) (IsPrimitiveRoot.coe_units_iff.1 (by simpa using hprim))
      (Units.ext (by rw [h1, hζ, map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]))
    have hc : Mc l₂ ≤ Mc l := Ideal.map_mono hb
    obtain ⟨z, z1, z2⟩ := hex (Over.mk x) (fun a => I'.ev l₂.M (e • a)) (I'.ev l₂.A)
      (fun a c => by rw [smul_add, I'.add]) (fun a => tateIso_ev_pow I' (M_pos l₂) _) (I'.add _)
      (tateIso_ev_pow I' l₂.A_pos)
    obtain ⟨w, -⟩ := (Hi _ z).1 (Set.subset_inter
      ((HU k x β hβ z).2 ⟨I', by rw [g1, IsUnit.unit_spec], z2, z1⟩)
      ((HU' _ z).1 ⟨fun a => by
          rw [z1, z1]
          exact add_map_idem he' (f := fun a => I'.ev l₂.M (e • a)) (fun a c => by rw [smul_add, I'.add])
            (fun a ha => (I'.ker _ (M_pos l₂) _).2 (modN_smul_Mb l₂ he ha)) a,
        fun a => by
          have hm : e • a ∈ Mc l • (⊤ : Submodule (𝓞 E) D.La) := Submodule.smul_mem_smul (hc he) Submodule.mem_top
          rw [MonObj.comp_pow, z1, ev_pow_div I' (M_pos l₂) hMM, g3 _ hm, ← h3 _ hm,
            add_map_idem (hb he') o.eta_add o.eta_ker, comp_toUnit_assoc],
        fun a => by rw [MonObj.comp_pow, z2, ev_pow_div I' l₂.A_pos hAA, g2, ← h2, comp_toUnit_assoc]⟩))
    obtain ⟨p, hp⟩ : pt ∈ Set.range x := by rw [hx]; rfl
    exact ⟨w.left p, by rw [← Scheme.Hom.comp_apply, Over.w w]; exact hp⟩
  · obtain ⟨c, hc⟩ := modN_smul_Mb l₂ he ha
    beta_reduce
    rw [← i1, hc, add_map_nsmul a1, p1, MonObj.comp_one]
  · beta_reduce
    rw [a2, MonObj.comp_mul]
  · beta_reduce
    rw [add_map_nsmul a2, p2, MonObj.comp_one]
  · beta_reduce
    rw [← MonObj.comp_pow, i2, comp_toUnit_assoc]
  · beta_reduce
    rw [← MonObj.comp_pow, i3, comp_toUnit_assoc]
  · obtain ⟨I, h1, h2, h3⟩ := (HU k x β hx (y ≫ i)).1 (by
      rintro _ ⟨p, rfl⟩
      exact (hir ⟨y.left p, by simp⟩).1)
    refine ⟨I, h1, fun a => by rw [← h2, Category.assoc], fun a ha => ?_⟩
    rw [← Category.assoc, h3]
    refine LevelTwist.ev_congr I (M_pos l₂) ?_
    obtain ⟨c, hc⟩ := modN_smul_Mc l₂ he' ha
    exact ⟨-c, by rw [smul_neg, ← hc, sub_smul, one_smul, neg_sub]⟩
  · exact (cancel_mono i).1 (hext _ _ _ (fun a => by simpa using h a) fun a => by simpa using h' a)
end GlobalTheory.LevCover
