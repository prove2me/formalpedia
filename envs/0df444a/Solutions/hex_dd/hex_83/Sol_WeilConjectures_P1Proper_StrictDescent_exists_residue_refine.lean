-- Prove2me | solution 1 for WeilConjectures.P1Proper.StrictDescent.exists_residue_refine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:22.793259+00:00
-- url     : https://prove2.me/submissions/8f5a4b9f-b53b-4a83-bc5a-168617e1775f

import Mathlib
import Definitions.hex_ef.hex_8f.Def_WeilConjectures_P1Proper_StrictDescentHeavy2
import Definitions.hex_0c.hex_95.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.StrictDescent.exists_residue_refine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  {s : Spec (.of Ω) ⟶ Spec (.of A)}

/-- Refinement of residue fields between henselized neighbourhoods -/
theorem _root_.solution (hAP : ∀ N : ANbhd s, APClass N.Bh) (N : ANbhd s)
    (C : Type) [CommRing C] [Algebra (ResidueField N.Bh) C]
    [Algebra.FiniteType (ResidueField N.Bh) C] (τ : C →+* ResidueField (OSh s))
    (hτ : τ.comp (algebraMap (ResidueField N.Bh) C) = ResidueField.map N.toOShh.toRingHom) :
    ∃ (A₂ : Type) (_ : CommRing A₂) (_ : IsLocalRing A₂) (_ : APClass A₂) (ψ : N.Bh →+* A₂)
      (_ : IsLocalHom ψ) (φ₂ : A₂ →+* OSh s) (_ : IsLocalHom φ₂),
      φ₂.comp ψ = N.toOShh.toRingHom ∧
      ∃ σ : C →+* ResidueField A₂, σ.comp (algebraMap (ResidueField N.Bh) C) =
        ResidueField.map ψ ∧ (ResidueField.map φ₂).comp σ = τ := by
  classical
  obtain ⟨n, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  choose x hx using fun i : Fin n ↦ residue_surjective (τ (F (MvPolynomial.X i)))
  obtain ⟨N₂, b', xs, hxs⟩ : ∃ (N₂ : ANbhd s) (_ : ANbhd.Hom N₂ N) (xs : Fin n → N₂.R),
      ∀ i, N₂.ι (xs i) = x i := by
    obtain ⟨R₂, g₂, _, ψ₂, h₂, b, xs, hxs⟩ := exists_refine s N.R (Spec.map N.φ) N.ψ N.h x
    obtain ⟨φ₂, rfl⟩ := Spec.map_surjective g₂
    exact ⟨⟨R₂, φ₂, ψ₂, h₂⟩, b, xs, hxs⟩
  have hcomp := ANbhd.toOShh_comp_hMap b'
  let κψ := ResidueField.map (ANbhd.hMap b')
  let κφ₂ := ResidueField.map N₂.toOShh.toRingHom
  let σ' : MvPolynomial (Fin n) (ResidueField N.Bh) →+* ResidueField N₂.Bh :=
    MvPolynomial.eval₂Hom κψ fun i ↦ resPt N₂ (xs i)
  have hκ : κφ₂.comp κψ = ResidueField.map N.toOShh.toRingHom := by
    rw [← ResidueField.map_comp]
    congr 1
  have key : κφ₂.comp σ' = τ.comp F.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · have h1 : κφ₂ (σ' (MvPolynomial.C a)) = κφ₂ (κψ a) := by
        simp [σ']
      rw [RingHom.comp_apply, h1, ← RingHom.comp_apply, hκ, ← hτ]
      simp
    · have h1 : σ' (MvPolynomial.X i) = resPt N₂ (xs i) := by simp [σ']
      rw [RingHom.comp_apply, h1, map_resPt]
      rw [hxs i, hx i]
      rfl
  have hker : RingHom.ker F.toRingHom ≤ RingHom.ker σ' := fun p hp ↦ by
    rw [RingHom.mem_ker] at hp ⊢
    apply κφ₂.injective
    rw [← RingHom.comp_apply, key, RingHom.comp_apply, hp, map_zero, map_zero]
  let σ : C →+* ResidueField N₂.Bh := RingHom.liftOfSurjective F.toRingHom hF ⟨σ', hker⟩
  have hσ (p : MvPolynomial (Fin n) (ResidueField N.Bh)) : σ (F p) = σ' p :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ p
  refine ⟨N₂.Bh, inferInstance, inferInstance, hAP N₂, ANbhd.hMap b',
    inferInstance, N₂.toOShh.toRingHom, inferInstance, hcomp, σ, ?_, ?_⟩
  · refine RingHom.ext fun a ↦ ?_
    have : algebraMap (ResidueField N.Bh) C a = F (MvPolynomial.C a) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [RingHom.comp_apply, this, hσ]
    simp [σ', κψ]
  · refine RingHom.ext fun c ↦ ?_
    obtain ⟨p, rfl⟩ := hF c
    rw [RingHom.comp_apply, hσ]
    exact RingHom.congr_fun key p

end WeilConjectures.P1Proper.StrictDescent
end

end
