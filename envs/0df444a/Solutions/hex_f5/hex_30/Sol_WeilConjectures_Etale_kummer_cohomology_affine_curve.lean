-- Prove2me | solution 1 for WeilConjectures.Etale.kummer_cohomology_affine_curve
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:21.863343+00:00
-- url     : https://prove2.me/submissions/ae2555de-78f9-40e3-9870-9528d22fd2fe

import Mathlib
import Definitions.hex_74.hex_9a.Def_WeilConjectures_Etale_CurveMu
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Theorems.hex_69.hex_b7.Thm_WeilConjectures_Etale_H_Gm_subsingleton_of_two_le

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.kummer_cohomology_affine_curve`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Kummer theory on an affine smooth curve -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    (Finite (Γ(X, ⊤)ˣ ⧸ (powMonoidHom (α := Γ(X, ⊤)ˣ) n).range) →
      Finite {x : (WeilConjectures.Etale.Gm X).H 1 // n • x = 0} →
        Finite ((WeilConjectures.Etale.mu X n).H 1)) ∧
    Nonempty (((WeilConjectures.Etale.Gm X).H 1 ⧸
        (nsmulAddMonoidHom (α := (WeilConjectures.Etale.Gm X).H 1) n).range) ≃+
      (WeilConjectures.Etale.mu X n).H 2) ∧
    ∀ m : ℕ, Subsingleton ((WeilConjectures.Etale.mu X n).H (m + 3)) := by
  classical
  have hu : IsUnit (n : Γ(X, ⊤)) := WeilConjectures.Etale.isUnit_natCast c n hn
  have hK := WeilConjectures.Etale.Kummer.shortExact (X := X) n hu
  obtain ⟨hAlg, hFD⟩ := WeilConjectures.Etale.exists_finiteDimensional_ratFunc c
  have h2 : ∀ m : ℕ, Subsingleton ((WeilConjectures.Etale.Gm X).H (m + 2)) :=
    fun m ↦ WeilConjectures.Etale.H_Gm_subsingleton_of_two_le c m
  refine ⟨?_, ⟨(@QuotientAddGroup.quotientAddEquivOfEq _ _ _ _
      (AddSubgroup.normal_of_isAddCommutative _) (AddSubgroup.normal_of_isAddCommutative _)
      (WeilConjectures.Etale.range_H_nsmul (X := X) n)).trans
      (WeilConjectures.Etale.cokerEquiv hK 1 (h2 0))⟩,
    fun m ↦ WeilConjectures.Etale.H_subsingleton_of_acyclic hK (m + 1) (h2 (m + 1))
      (h2 m)⟩
  intro hU hT

  let A := (WeilConjectures.Etale.Gm X).H 0
  let R : AddSubgroup A :=
    (Sheaf.H.map (n • 𝟙 (WeilConjectures.Etale.Gm X)) 0).range
  let e := Sheaf.H.equiv₀ (WeilConjectures.Etale.Gm X)
    (WeilConjectures.Etale.termIsTerminal X)
  let u : A →+ Additive Γ(X, ⊤)ˣ :=
    { toFun := fun x ↦ Additive.ofMul (WeilConjectures.Etale.Gm.unit X (e x))
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun x y ↦ by rw [map_add]; rfl }
  let P := (powMonoidHom (α := Γ(X, ⊤)ˣ) n).range
  let Φ : A →+ Additive (Γ(X, ⊤)ˣ ⧸ P) := (MonoidHom.toAdditive (QuotientGroup.mk' P)).comp u
  have hΦ : ∀ x : A, Φ x = Additive.ofMul (QuotientGroup.mk (u x).toMul : Γ(X, ⊤)ˣ ⧸ P) :=
    fun x ↦ rfl
  have hRΦ : R ≤ Φ.ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, WeilConjectures.Etale.H_map_nsmul_id, map_nsmul, hΦ,
      ← ofMul_pow, ← QuotientGroup.mk_pow]
    show Additive.ofMul (QuotientGroup.mk ((u x).toMul ^ n) : Γ(X, ⊤)ˣ ⧸ P) = 0
    rw [(QuotientGroup.eq_one_iff ((u x).toMul ^ n)).2
      (MonoidHom.mem_range.2 ⟨(u x).toMul, rfl⟩)]
    rfl
  have hΦR : Φ.ker ≤ R := by
    intro x hx
    rw [AddMonoidHom.mem_ker, hΦ] at hx
    have h1 : (QuotientGroup.mk (u x).toMul : Γ(X, ⊤)ˣ ⧸ P) = 1 := by
      rw [← ofMul_eq_zero]; exact hx
    obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff _).1 h1
    refine ⟨e.symm (WeilConjectures.Etale.Gm.mk X v), ?_⟩
    rw [WeilConjectures.Etale.H_map_nsmul_id, ← map_nsmul, AddEquiv.symm_apply_eq]
    apply WeilConjectures.Etale.Gm.unit_injective
    rw [WeilConjectures.Etale.Gm.unit_nsmul, WeilConjectures.Etale.Gm.unit_mk]
    exact hv

  let δ := WeilConjectures.Etale.bdry hK 0
  have hδR : ∀ x : A, x ∈ R → δ x = 0 := by
    intro x hx
    rw [← AddMonoidHom.mem_ker, WeilConjectures.Etale.bdry_ker]
    exact hx
  have hδ : Finite δ.range := by
    have : Finite (Additive (Γ(X, ⊤)ˣ ⧸ P)) := Finite.of_equiv _ Additive.ofMul
    have hpre : ∀ y : δ.range, ∃ x : A, δ x = y := fun y ↦ AddMonoidHom.mem_range.1 y.2
    refine Finite.of_injective (fun y : δ.range ↦ Φ (Classical.choose (hpre y))) ?_
    intro y z h
    have hy := Classical.choose_spec (hpre y)
    have hz := Classical.choose_spec (hpre z)
    have h0 : Classical.choose (hpre y) - Classical.choose (hpre z) ∈ R := hΦR (by
      rw [AddMonoidHom.mem_ker, map_sub]; exact sub_eq_zero.2 h)
    apply Subtype.ext
    rw [← hy, ← hz, ← sub_eq_zero, ← map_sub]
    exact hδR _ h0

  let f₁ := Sheaf.H.map (WeilConjectures.Etale.Kummer.shortComplex X n).f 1
  have hker : f₁.ker ≤ δ.range := by
    intro x hx
    rw [AddMonoidHom.mem_ker, Sheaf.H.map_apply] at hx
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hK x hx (zero_add 1)
    exact ⟨x₃, hx₃⟩
  have hk1 : Finite f₁.ker :=
    Finite.of_injective (AddSubgroup.inclusion hker) (AddSubgroup.inclusion_injective hker)
  have hr1 : Finite f₁.range := by
    have hrg := WeilConjectures.Etale.map_f_range hK 1
    refine Finite.of_injective (fun y : f₁.range ↦
      (⟨(y : (WeilConjectures.Etale.Gm X).H 1), ?_⟩ :
        {x : (WeilConjectures.Etale.Gm X).H 1 // n • x = 0})) ?_
    · have hy : (y : (WeilConjectures.Etale.Gm X).H 1) ∈
          (Sheaf.H.map (WeilConjectures.Etale.Kummer.shortComplex X n).g 1).ker := by
        rw [← hrg]; exact y.2
      rw [AddMonoidHom.mem_ker] at hy
      rw [← WeilConjectures.Etale.H_map_nsmul_id]
      exact hy
    · intro y z h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h
  have hq : Finite ((WeilConjectures.Etale.mu X n).H 1 ⧸ f₁.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f₁).symm.toEquiv
  apply Nat.finite_of_card_ne_zero
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f₁.ker]
  exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
end

end
