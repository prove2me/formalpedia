-- Prove2me | solution 1 for GlobalTheory.HeckeKerAll.exists_heckeKer_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:50.399856+00:00
-- url     : https://prove2.me/submissions/67be9796-0368-4411-adcb-06eda9dd8368

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNsmulOfDvd
import Theorems.hex_54.hex_15.Thm_GlobalTheory_HeckeKerAll_exists_sublattice
import Theorems.hex_cd.hex_6f.Thm_GlobalTheory_HeckeKerAll_exists_lagrangian
import Theorems.hex_5b.hex_40.Thm_GlobalTheory_HeckeKerAll_card_image_ev
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_HeckeTate_bar_bar
import Theorems.hex_64.hex_85.Thm_GlobalTheory_HeckeTate_ev_nsmul
import Theorems.hex_b8.hex_6b.Thm_GlobalTheory_HeckeTate_ev_zero
import Theorems.hex_7c.hex_27.Thm_GlobalTheory_HeckeTate_form_apply
import Theorems.hex_2f.hex_3a.Thm_GlobalTheory_HeckeTate_form_isUnimod
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_5f.hex_53.Thm_GlobalTheory_datum_finrank_int
import Theorems.hex_8d.hex_dd.Thm_GlobalTheory_datum_free_int
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckeKerAll
open GlobalTheory.HeckeTate GlobalTheory.HeckeKerModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.HeckeKerAll
theorem _root_.solution {S : Scheme.{0}} {l : Level H} {B : Type} [CommRing B] {b : Base l B} {s : S ⟶ Sp B}
    (o : Obj D l b s) (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S) (β : B →+* k) (hx : x ≫ s = spMap β)
    (P : Ideal (𝓞 E)) (p i : ℕ) (hP : P.IsMaximal) (hPP : P ⊔ P.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤) (hp : 0 < p)
    (hpP : (p : 𝓞 E) ∈ P) (hi : i ≤ D.p + D.q) : ∃ C, o.t.HeckeKer (Over.mk x) D P p i C := by
  classical
  obtain ⟨-, I, -, -, -⟩ := o.geom k x β hx
  have : Module.Finite (𝓞 E) D.La := D.fin
  have : Module.Projective (𝓞 E) D.La := D.proj
  have : Module.Free ℤ D.La := GlobalTheory.datum_free_int D
  have : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  have hrk := GlobalTheory.datum_finrank_int D
  have hp0 : p ≠ 0 := hp.ne'
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hU := GlobalTheory.HeckeTate.form_isUnimod D
  have hU' := hU
  unfold IsUnimod at hU'
  obtain ⟨-, -, hbij⟩ := hU'
  have hcan : ∀ u v : D.La, p • u = p • v → u = v := by
    intro u v huv
    apply hbij.1
    ext y
    apply mul_left_cancel₀ hp'
    have := congrArg (fun z => GlobalTheory.HeckeTate.form D z y) huv
    simpa [map_nsmul] using this
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1
    (show (1 : 𝓞 E) ∈ P ⊔ Ideal.map (H.bar : 𝓞 E →+* 𝓞 E) P by rw [hPP]; exact Submodule.mem_top)
  rw [Ideal.map_comap_of_equiv] at hc
  have hb : H.bar.symm c ∈ P := hc
  have hab : a + H.bar (H.bar.symm c) = 1 := by rw [RingEquiv.apply_symm_apply]; exact hac
  obtain ⟨L, hL, hLi⟩ := exists_sublattice (R := 𝓞 E) (M := D.La) P hP (i := i) (by rw [D.rank]; exact hi)
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := exists_lagrangian hU P ha hb hab (GlobalTheory.HeckeTate.bar_bar H) hp0 hpP L hL
  have hpL : ∀ z : D.La, p • z ∈ L := fun z => by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact hL _ hpP z
  let C : Subgroup (Over.mk x ⟶ o.t.G) :=
    { carrier := {g | ∃ y ∈ N, I.ev (p * p) y = g}
      mul_mem' := by
        rintro _ _ ⟨a1, h1, rfl⟩ ⟨a2, h2, rfl⟩
        exact ⟨a1 + a2, N.add_mem h1 h2, I.add _ _ _⟩
      one_mem' := ⟨0, N.zero_mem, GlobalTheory.HeckeTate.ev_zero I _⟩
      inv_mem' := by
        rintro _ ⟨a1, h1, rfl⟩
        refine ⟨-a1, N.neg_mem h1, ?_⟩
        rw [eq_inv_iff_mul_eq_one, ← I.add, neg_add_cancel, GlobalTheory.HeckeTate.ev_zero] }
  have hC : ∀ g, g ∈ C ↔ ∃ y ∈ N, I.ev (p * p) y = g := fun g => Iff.rfl
  refine ⟨C, ?_⟩
  unfold SAB.HeckeKer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg d
    obtain ⟨y, hy, rfl⟩ := (hC g).1 hg
    exact (hC _).2 ⟨d • y, N.smul_mem d hy, I.lin _ _ _⟩
  · intro J hJ g hg
    have hg' : ∀ d ∈ J, g ≫ o.t.act.act d = 1 := hg
    have hpJP : (p : 𝓞 E) ∈ J * P := by rw [hJ]; exact Ideal.mem_span_singleton_self _
    have hpJ : (p : 𝓞 E) ∈ J := Ideal.mul_le_left hpJP
    have hgp : g ^ p = 1 := by
      rw [← GlobalTheory.HeckeKerModel.comp_act_natCast]
      exact hg' _ hpJ
    obtain ⟨a', ha'⟩ := (I.onto p hp g).1 hgp
    have hgE : I.ev (p * p) (p • a') = g := by
      rw [GlobalTheory.HeckeTate.ev_nsmul, I.tower p p hp hp, ha']
    have hJa : ∀ d ∈ J, ∃ w, d • a' = p • w := by
      intro d hd
      have h0 : I.ev (p * p) (d • (p • a')) = 1 := by
        rw [I.lin, hgE]
        exact hg' d hd
      obtain ⟨b', hb'⟩ := (I.ker (p * p) hpp _).1 h0
      refine ⟨b', hcan _ _ ?_⟩
      rw [← smul_comm d p a', hb', mul_smul]
    have key : ∀ r ∈ J * P, ∃ y ∈ L, r • a' = p • y := by
      intro r hr
      refine Submodule.mul_induction_on (C := fun r => ∃ y ∈ L, r • a' = p • y) hr ?_ ?_
      · intro d hd e he
        obtain ⟨w, hw⟩ := hJa d hd
        refine ⟨e • w, hL e he w, ?_⟩
        rw [mul_comm, mul_smul, hw, smul_comm e p w]
      · rintro r1 r2 ⟨y1, hy1, e1⟩ ⟨y2, hy2, e2⟩
        exact ⟨y1 + y2, L.add_mem hy1 hy2, by rw [add_smul, e1, e2, smul_add]⟩
    obtain ⟨y, hy, hyeq⟩ := key (p : 𝓞 E) hpJP
    rw [Nat.cast_smul_eq_nsmul] at hyeq
    have ha'L : a' ∈ L := (hcan _ _ hyeq) ▸ hy
    exact (hC g).2 ⟨p • a', (hN1 a').2 ha'L, hgE⟩
  · intro g hg d hd
    obtain ⟨y, hy, rfl⟩ := (hC g).1 hg
    show I.ev (p * p) y ≫ o.t.act.act d = 1
    rw [← I.lin, I.ker (p * p) hpp]
    refine Submodule.mul_induction_on (C := fun r => ∃ b, r • y = (p * p) • b) hd ?_ ?_
    · intro r hr e he
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [Ideal.map_comap_of_equiv] at he
      have he' : H.bar.symm e ∈ P := he
      obtain ⟨z, hz⟩ := hN2 _ he' y hy
      rw [RingEquiv.apply_symm_apply] at hz
      refine ⟨t • z, ?_⟩
      calc (t * ↑p * e) • y = t • ((p : 𝓞 E) • (e • y)) := by rw [mul_smul, mul_smul]
        _ = (p * p) • (t • z) := by
          rw [hz, Nat.cast_smul_eq_nsmul, smul_comm t p (p • z), smul_comm t p z, mul_smul]
    · rintro r1 r2 ⟨b1, e1⟩ ⟨b2, e2⟩
      exact ⟨b1 + b2, by rw [add_smul, e1, e2, smul_add]⟩
  · intro g hg g' hg'
    obtain ⟨y1, hy1, rfl⟩ := (hC g).1 hg
    obtain ⟨y2, hy2, rfl⟩ := (hC g').1 hg'
    have hw := I.isom (p * p) hpp y1 y2
    obtain ⟨k3, hk3⟩ := hN3 y1 hy1 y2 hy2
    rw [GlobalTheory.HeckeTate.form_apply] at hk3
    have hz : I.ζ (p * p) ^ (D.EF y1 y2) = 1 := by
      rw [hk3, zpow_mul, zpow_natCast, (I.ζ_prim (p * p) hpp).pow_eq_one, one_zpow]
    rw [hz] at hw
    convert hw using 1 <;> first | (push_cast; ring) | (symm; exact map_one _)
  · rw [show Nat.card C = Nat.card (C : Set (Over.mk x ⟶ o.t.G)) from rfl,
      card_image_ev I hpp N.toAddSubgroup _ (fun g => hC g), hN4, hrk]
  · have hT : ∀ g, g ∈ o.t.tors (Over.mk x) (Ideal.span {(p : 𝓞 E)}) ↔
        ∃ a ∈ (⊤ : AddSubgroup D.La), I.ev p a = g := by
      intro g
      rw [GlobalTheory.HeckeKerModel.mem_tors_span, I.onto p hp]
      simp
    have hCT : ∀ g, g ∈ (C : Set (Over.mk x ⟶ o.t.G)) ∩ o.t.tors (Over.mk x) (Ideal.span {(p : 𝓞 E)}) ↔
        ∃ a ∈ L.toAddSubgroup, I.ev p a = g := by
      intro g
      rw [Set.mem_inter_iff, GlobalTheory.HeckeKerModel.mem_tors_span]
      constructor
      · rintro ⟨hg, hgp⟩
        obtain ⟨y, hy, rfl⟩ := (hC _).1 hg
        rw [← GlobalTheory.HeckeTate.ev_nsmul, I.ker _ hpp] at hgp
        obtain ⟨b', hb'⟩ := hgp
        have hyb : y = p • b' := hcan _ _ (by rw [hb', mul_smul])
        subst hyb
        exact ⟨b', (hN1 b').1 hy, by rw [GlobalTheory.HeckeTate.ev_nsmul, I.tower p p hp hp]⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(hC _).2 ⟨p • z, (hN1 z).2 hz, by rw [GlobalTheory.HeckeTate.ev_nsmul, I.tower p p hp hp]⟩, ?_⟩
        rw [← GlobalTheory.HeckeTate.ev_nsmul, I.ker p hp]
        exact ⟨z, rfl⟩
    have hKL : (nsmulAddMonoidHom (α := D.La) p).range ≤ L.toAddSubgroup := by
      rintro _ ⟨w, rfl⟩
      exact hpL w
    rw [card_image_ev I hp ⊤ _ hT, card_image_ev I hp L.toAddSubgroup _ hCT,
      AddSubgroup.relIndex_top_right, Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hLi,
      AddSubgroup.relIndex_mul_index hKL]
end GlobalTheory.HeckeKerAll
