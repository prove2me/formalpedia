-- Prove2me | solution 1 for GlobalTheory.HeckeKerAll.exists_lagrangian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:45.428801+00:00
-- url     : https://prove2.me/submissions/ccd2156a-dbc7-4b45-a36e-4a8aa4cb8bc8

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNsmulOfDvd
import Theorems.hex_da.hex_9d.Thm_GlobalTheory_HeckeKerAll_exists_nsmul_of_dvd
import Theorems.hex_56.hex_6a.Thm_GlobalTheory_HeckeKerAll_relIndex_orth
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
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
namespace GlobalTheory.HeckeKerAll
theorem _root_.solution {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {σ : R ≃+* R} {B : M →+ M →+ ℤ} (h : IsUnimod σ B) (P : Ideal R) {a b : R} (ha : a ∈ P)
    (hb : b ∈ P) (hab : a + σ b = 1) (hσ : ∀ a, σ (σ a) = a) {p : ℕ} (hp : p ≠ 0) (hpP : (p : R) ∈ P)
    (L : Submodule R M) (hL : ∀ a ∈ P, ∀ x, a • x ∈ L) :
    ∃ N : Submodule R M, (∀ z, p • z ∈ N ↔ z ∈ L) ∧ (∀ c ∈ P, ∀ x ∈ N, ∃ z, σ c • x = p • z) ∧
      (∀ x ∈ N, ∀ y ∈ N, ((p * p : ℕ) : ℤ) ∣ B x y) ∧
      (nsmulAddMonoidHom (α := M) (p * p)).range.relIndex N.toAddSubgroup = p ^ Module.finrank ℤ M := by
  unfold IsUnimod at h
  obtain ⟨halt, hsesq, hbij⟩ := h
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hBn : ∀ (k : ℕ) (u y : M), B (k • u) y = k * B u y := by intro k u y; simp [map_nsmul]
  have hBn2 : ∀ (k : ℕ) (u y : M), B u (k • y) = k * B u y := by intro k u y; simp [map_nsmul]
  have hcan : ∀ u v : M, p • u = p • v → u = v := by
    intro u v huv
    apply hbij.1
    ext y
    apply mul_left_cancel₀ hp'
    rw [← hBn, ← hBn, huv]
  have hpL : ∀ z, p • z ∈ L := fun z => by
    rw [← Nat.cast_smul_eq_nsmul R]
    exact hL _ hpP z
  let X : Submodule R M :=
    { carrier := {x | ∀ z ∈ L, (p : ℤ) ∣ B x z}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at *
        intro z hz
        simpa using dvd_add (hx z hz) (hy z hz)
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        intro z _
        simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq] at *
        intro z hz
        rw [hsesq]
        exact hx _ (L.smul_mem _ hz) }
  have hX : ∀ x, x ∈ X ↔ ∀ z ∈ L, (p : ℤ) ∣ B x z := fun x => Iff.rfl
  have kX : ∀ c ∈ P, ∀ x ∈ X, ∃ w, σ c • x = p • w := by
    intro c hc x hx
    obtain ⟨w, hw⟩ := exists_nsmul_of_dvd B hbij hp (x := σ c • x) fun y => by
      rw [hsesq, hσ]
      exact (hX x).1 hx _ (hL c hc y)
    exact ⟨w, hw.symm⟩
  let N : Submodule R M :=
    { carrier := {y | ∃ l ∈ L, ∃ x ∈ X, y = p • l + a • x}
      add_mem' := by
        rintro _ _ ⟨l1, hl1, x1, hx1, rfl⟩ ⟨l2, hl2, x2, hx2, rfl⟩
        exact ⟨l1 + l2, L.add_mem hl1 hl2, x1 + x2, X.add_mem hx1 hx2, by rw [smul_add, smul_add]; abel⟩
      zero_mem' := ⟨0, L.zero_mem, 0, X.zero_mem, by simp⟩
      smul_mem' := by
        rintro c _ ⟨l, hl, x, hx, rfl⟩
        exact ⟨c • l, L.smul_mem c hl, c • x, X.smul_mem c hx, by
          rw [smul_add, smul_comm c p l, smul_comm c a x]⟩ }
  have hN : ∀ y, y ∈ N ↔ ∃ l ∈ L, ∃ x ∈ X, y = p • l + a • x := fun y => Iff.rfl
  have h1 : ∀ z, p • z ∈ N ↔ z ∈ L := by
    intro z
    rw [hN]
    constructor
    · rintro ⟨l, hl, x, hx, e⟩
      obtain ⟨w', hw'⟩ := kX b hb x hx
      have hw : p • (z - l) = a • x := by rw [smul_sub, e]; abel
      have hs : σ b • (z - l) = a • w' := by
        apply hcan
        rw [smul_comm p (σ b) (z - l), hw, smul_comm (σ b) a x, hw', smul_comm a p w']
      have hzl : z - l ∈ L := by
        have e2 : z - l = a • (z - l) + σ b • (z - l) := by rw [← add_smul, hab, one_smul]
        rw [e2, hs]
        exact L.add_mem (hL a ha _) (hL a ha _)
      simpa using L.add_mem hzl hl
    · intro hz
      exact ⟨z, hz, 0, X.zero_mem, by simp⟩
  have h2 : ∀ c ∈ P, ∀ x ∈ N, ∃ z, σ c • x = p • z := by
    intro c hc y hy
    obtain ⟨l, hl, x, hx, rfl⟩ := (hN y).1 hy
    obtain ⟨w, hw⟩ := kX c hc x hx
    exact ⟨σ c • l + a • w, by
      rw [smul_add, smul_add, smul_comm (σ c) p l, smul_comm (σ c) a x, hw, smul_comm a p w]⟩
  have h3 : ∀ x ∈ N, ∀ y ∈ N, ((p * p : ℕ) : ℤ) ∣ B x y := by
    intro x hx y hy
    obtain ⟨l1, hl1, x1, hx1, rfl⟩ := (hN x).1 hx
    obtain ⟨l2, hl2, x2, hx2, rfl⟩ := (hN y).1 hy
    obtain ⟨w, hw⟩ := kX a ha x2 hx2
    obtain ⟨k1, hk1⟩ : (p : ℤ) ∣ B (a • x2) l1 := (hX _).1 (X.smul_mem a hx2) l1 hl1
    obtain ⟨k2, hk2⟩ : (p : ℤ) ∣ B (a • x1) l2 := (hX _).1 (X.smul_mem a hx1) l2 hl2
    obtain ⟨k3, hk3⟩ : (p : ℤ) ∣ B x1 (a • w) := (hX _).1 hx1 _ (hL a ha w)
    have e4 : B (a • x1) (a • x2) = p * B x1 (a • w) := by
      rw [hsesq, smul_comm (σ a) a x2, hw, smul_comm a p w, hBn2]
    have e2 : B l1 (a • x2) = - B (a • x2) l1 := by rw [halt]
    refine ⟨B l1 l2 - k1 + k2 + k3, ?_⟩
    simp only [map_add, AddMonoidHom.add_apply, hBn, hBn2, e4, e2, hk1, hk2, hk3]
    push_cast
    ring
  have hdd : ∀ l : M, (∀ y ∈ X, (p : ℤ) ∣ B l y) → l ∈ L := by
    have hKL : (nsmulAddMonoidHom (α := M) p).range ≤ L.toAddSubgroup := by
      rintro _ ⟨w, rfl⟩
      exact hpL w
    have hKX : (nsmulAddMonoidHom (α := M) p).range ≤ X.toAddSubgroup := by
      rintro _ ⟨w, rfl⟩
      show p • w ∈ X
      rw [hX]
      intro z _
      rw [hBn]
      exact dvd_mul_right _ _
    let L2 : AddSubgroup M :=
      { carrier := {l | ∀ y ∈ X, (p : ℤ) ∣ B l y}
        add_mem' := by
          intro u v hu hv
          simp only [Set.mem_ofPred_eq] at *
          intro y hy
          simpa using dvd_add (hu y hy) (hv y hy)
        zero_mem' := by
          simp only [Set.mem_ofPred_eq]
          intro y _
          simp
        neg_mem' := by
          intro u hu
          simp only [Set.mem_ofPred_eq] at *
          intro y hy
          simpa using (hu y hy).neg_right }
    have o1 : (nsmulAddMonoidHom (α := M) p).range.relIndex L.toAddSubgroup *
        (nsmulAddMonoidHom (α := M) p).range.relIndex X.toAddSubgroup = p ^ Module.finrank ℤ M :=
      relIndex_orth B hbij hp L.toAddSubgroup X.toAddSubgroup hKL (fun x => hX x)
    have o2 : (nsmulAddMonoidHom (α := M) p).range.relIndex X.toAddSubgroup *
        (nsmulAddMonoidHom (α := M) p).range.relIndex L2 = p ^ Module.finrank ℤ M :=
      relIndex_orth B hbij hp X.toAddSubgroup L2 hKX (fun x => Iff.rfl)
    have hLL2 : L.toAddSubgroup ≤ L2 := by
      intro l hl
      show ∀ y ∈ X, (p : ℤ) ∣ B l y
      intro y hy
      rw [halt]
      exact ((hX y).1 hy l hl).neg_right
    have o3 := AddSubgroup.relIndex_mul_relIndex _ _ _ hKL hLL2
    have hX0 : (nsmulAddMonoidHom (α := M) p).range.relIndex X.toAddSubgroup ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at o2
      exact pow_ne_zero _ hp o2.symm
    have hL0 : (nsmulAddMonoidHom (α := M) p).range.relIndex L.toAddSubgroup ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at o1
      exact pow_ne_zero _ hp o1.symm
    have eq12 : (nsmulAddMonoidHom (α := M) p).range.relIndex L.toAddSubgroup =
        (nsmulAddMonoidHom (α := M) p).range.relIndex L2 := by
      apply mul_right_cancel₀ hX0
      rw [o1, mul_comm, o2]
    have hone : L.toAddSubgroup.relIndex L2 = 1 := by
      apply mul_left_cancel₀ hL0
      rw [o3, Nat.mul_one, eq12]
    intro l hl
    exact AddSubgroup.relIndex_eq_one.1 hone hl
  have hKN : (nsmulAddMonoidHom (α := M) (p * p)).range ≤ N.toAddSubgroup := by
    rintro _ ⟨w, rfl⟩
    show (p * p) • w ∈ N
    rw [mul_smul]
    exact (h1 _).2 (hpL w)
  have hself : ∀ x, x ∈ N.toAddSubgroup ↔ ∀ y ∈ N.toAddSubgroup, ((p * p : ℕ) : ℤ) ∣ B x y := by
    intro x
    constructor
    · intro hx y hy
      exact h3 x hx y hy
    · intro hx
      have hxX : x ∈ X := by
        rw [hX]
        intro z hz
        have := hx (p • z) ((h1 z).2 hz)
        rw [hBn2, Nat.cast_mul] at this
        exact (mul_dvd_mul_iff_left hp').1 this
      obtain ⟨l, hl⟩ := kX b hb x hxX
      have hlL : l ∈ L := by
        apply hdd
        intro y hy
        obtain ⟨w, hw⟩ := kX b hb y hy
        have hby : b • y ∈ N := (hN _).2 ⟨b • w, hL b hb w, b • y, X.smul_mem b hy, by
          calc b • y = a • (b • y) + σ b • (b • y) := by rw [← add_smul, hab, one_smul]
            _ = p • (b • w) + a • (b • y) := by rw [smul_comm (σ b) b y, hw, smul_comm b p w, add_comm]⟩
        have e : B x (b • y) = p * B l y := by
          rw [← hBn, ← hl, hsesq, hσ]
        have := hx (b • y) hby
        rw [e, Nat.cast_mul] at this
        exact (mul_dvd_mul_iff_left hp').1 this
      show x ∈ N
      refine (hN x).2 ⟨l, hlL, x, hxX, ?_⟩
      calc x = a • x + σ b • x := by rw [← add_smul, hab, one_smul]
        _ = p • l + a • x := by rw [hl, add_comm]
  refine ⟨N, h1, h2, h3, ?_⟩
  have o := relIndex_orth B hbij (m := p * p) (mul_ne_zero hp hp) N.toAddSubgroup N.toAddSubgroup hKN hself
  exact Nat.mul_self_inj.1 (o.trans (mul_pow p p _))
end GlobalTheory.HeckeKerAll
