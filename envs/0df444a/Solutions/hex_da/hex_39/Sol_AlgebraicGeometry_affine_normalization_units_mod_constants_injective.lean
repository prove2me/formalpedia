-- Prove2me | solution 1 for AlgebraicGeometry.affine_normalization_units_mod_constants_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:39.851366+00:00
-- url     : https://prove2.me/submissions/76135847-4264-42ae-9261-6a1e3e80afc6

import Mathlib
import Definitions.hex_04.hex_89.Def_AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration
import Theorems.hex_0b.hex_17.Thm_AlgebraicGeometry_affine_projective_closure_normalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.affine_normalization_units_mod_constants_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.BoundaryUnits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem group_fg_of_injective
    {G H : Type u} [hG : Group G] [hH : Group H]
    (hcG : ∀ a b : G, a * b = b * a) (hcH : ∀ a b : H, a * b = b * a)
    (φ : G →* H) (hinj : Function.Injective φ) (hfg : Group.FG H) : Group.FG G := by
  letI : CommGroup G := { hG with mul_comm := hcG }
  letI : CommGroup H := { hH with mul_comm := hcH }
  letI instAddFG : AddGroup.FG (Additive H) := GroupFG.iff_add_fg.mp hfg
  letI instFinite : Module.Finite ℤ (Additive H) := Module.Finite.iff_addGroup_fg.mpr instAddFG
  letI instNoetherian : _root_.IsNoetherian ℤ (Additive H) := inferInstance
  have hLinearInj : Function.Injective φ.toAdditive.toIntLinearMap := hinj
  have hFiniteG : Module.Finite ℤ (Additive G) :=
    Module.Finite.of_injective φ.toAdditive.toIntLinearMap hLinearInj
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hFiniteG)

private theorem quotient_units_of_injective_sections
    (k : Type u) [hk : Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (p : Y ⟶ X)
    (hinj : Function.Injective p.appTop.hom) :
    ∃ φ : (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) →*
        (Γ(Y, ⊤)ˣ ⧸ constantUnits k Y (p ≫ f) ⊤),
      Function.Injective φ ∧
      (∀ a : Γ(X, ⊤)ˣ, φ (QuotientGroup.mk a) =
        QuotientGroup.mk ((Units.map p.appTop.hom.toMonoidHom) a)) := by
  let h : Γ(X, ⊤)ˣ →* Γ(Y, ⊤)ˣ := Units.map p.appTop.hom.toMonoidHom
  let a : kˣ →* Γ(X, ⊤)ˣ :=
    Units.map (constantsRingHom k X f ⊤).toMonoidHom
  let b : kˣ →* Γ(Y, ⊤)ˣ :=
    Units.map (constantsRingHom k Y (p ≫ f) ⊤).toMonoidHom
  have hh : Function.Injective h := by
    intro x y hxy
    apply Units.ext
    apply hinj
    exact congrArg Units.val hxy
  have hconst : ∀ t : kˣ, h (a t) = b t := by
    intro t
    apply Units.ext
    simp [h, a, b, constantsRingHom]
    rfl
  let N : Subgroup Γ(X, ⊤)ˣ := constantUnits k X f ⊤
  let M : Subgroup Γ(Y, ⊤)ˣ := constantUnits k Y (p ≫ f) ⊤
  have hle : N ≤ M.comap h := by
    intro x hx
    change x ∈ a.range at hx
    change h x ∈ b.range
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t, (hconst t).symm⟩
  have heq : M.comap h = N := by
    apply le_antisymm
    · intro x hx
      change h x ∈ b.range at hx
      change x ∈ a.range
      obtain ⟨t, ht⟩ := hx
      have hxt : h x = h (a t) := ht.symm.trans (hconst t).symm
      exact ⟨t, (hh hxt).symm⟩
    · exact hle
  let φ := QuotientGroup.map N M h hle
  have hφ : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, heq,
      QuotientGroup.map_mk'_self]
  refine ⟨φ, hφ, ?_⟩
  intro x
  rfl

/-- Reduction to the normalization of a projective closure -/
theorem _root_.solution
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [hXint : IsIntegral X] [hXaffine : IsAffine X]
    [hf : LocallyOfFiniteType f] :
    ∃ (n : ℕ)
      (chart : 𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      (e : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
      (hZint : IsIntegral (e ≫ chart).image)
      (hZqs : QuasiSeparatedSpace (e ≫ chart).image),
      letI instZint : IsIntegral (e ≫ chart).image := hZint
      letI instZqs : QuasiSeparatedSpace (e ≫ chart).image := hZqs
      let Z := (e ≫ chart).image
      let η := Z.fromSpecStalk (genericPoint Z)
      let ν := η.fromNormalization
      let j := (e ≫ chart).toImage
      let Xnorm := pullback ν j
      let p : Xnorm ⟶ X := pullback.snd ν j
      IsOpenImmersion chart ∧ IsClosedImmersion e ∧
      e ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = f ∧
      chart ≫ ProjSpace.π k n = (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ∧
      IsOpenImmersion j ∧ IsFinite ν ∧ Surjective ν ∧
      IsIntegral η.normalization ∧
      (∀ x : η.normalization, IsIntegrallyClosed (η.normalization.presheaf.stalk x)) ∧
      IsProper (ν ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n) ∧
      IsOpenImmersion (pullback.fst ν j) ∧ Surjective p ∧
      ∃ φ : (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) →*
          (Γ(Xnorm, ⊤)ˣ ⧸ constantUnits k Xnorm (p ≫ f) ⊤),
        Function.Injective φ ∧
        (∀ a : Γ(X, ⊤)ˣ, φ (QuotientGroup.mk a) =
          QuotientGroup.mk ((Units.map p.appTop.hom.toMonoidHom) a)) ∧
        (Group.FG (Γ(Xnorm, ⊤)ˣ ⧸ constantUnits k Xnorm (p ≫ f) ⊤) →
          Group.FG (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤)) := by
  obtain ⟨n, chart, e, hZint, hZqs, hchart, hchartRange, hchartOver,
    he, heOver, hj, hZclosed, hclosure, hfinite, hdom, hsurj, hnormInt,
    hnorm, hproper⟩ := affine_projective_closure_normalization k X f
  letI instZint : IsIntegral (e ≫ chart).image := hZint
  letI instZqs : QuasiSeparatedSpace (e ≫ chart).image := hZqs
  let Z := (e ≫ chart).image
  let η := Z.fromSpecStalk (genericPoint Z)
  let ν := η.fromNormalization
  let j := (e ≫ chart).toImage
  let Xnorm := pullback ν j
  let p : Xnorm ⟶ X := pullback.snd ν j
  letI instJOpen : IsOpenImmersion j := hj
  letI instNuFinite : IsFinite ν := hfinite
  letI instNuSurj : Surjective ν := hsurj
  have hPopen : IsOpenImmersion (pullback.fst ν j) := inferInstance
  letI instPsurj : Surjective p := inferInstance
  letI instPfinite : IsFinite p := inferInstance
  letI instPdominant : IsDominant p := inferInstance
  letI instPschematic : IsSchemeTheoreticallyDominant p :=
    IsSchemeTheoreticallyDominant.of_isDominant p
  have hinj : Function.Injective p.appTop.hom := p.app_injective ⊤
  obtain ⟨φ, hφ, hφmk⟩ := quotient_units_of_injective_sections k f p hinj
  refine ⟨n, chart, e, hZint, hZqs, hchart, he, heOver, hchartOver,
    hj, hfinite, hsurj, hnormInt, hnorm, hproper, hPopen, instPsurj, φ, hφ, hφmk, ?_⟩
  exact group_fg_of_injective (fun x y => mul_comm x y) (fun x y => mul_comm x y) φ hφ

end AlgebraicGeometry
end

end
