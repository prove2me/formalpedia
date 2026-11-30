-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:29:51.992514+00:00
-- url     : https://prove2.me/submissions/1832d1ab-3bc3-4413-b979-ade8b718596c

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
import Theorems.hex_56.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_mem_span_basis_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
theorem _root_.solution {E : Type} [Field E] [NumberField E] {Ω W J C X : Type} [Field Ω] [AddCommGroup W]
    [Module Ω W] [Fintype J] [DecidableEq J] (B : Module.Basis J Ω W) (ρ : 𝓞 E →+* Module.End Ω W)
    (R : Subring Ω) (L : Submodule R W) (hL : L = Submodule.span R (Set.range B))
    (hst : ∀ a, ∀ h ∈ L, ρ a h ∈ L) [Field C] [AddCommGroup X] [Module C X]
    (F : Module.Basis J C X) (ψ : R →+* C) :
    ∃ (ρX : 𝓞 E →+* Module.End C X) (ev : L →ₛₗ[ψ] X),
      (∀ (h : L) (i : J) (r : R), B.repr (h : W) i = r → F.repr (ev h) i = ψ r) ∧
      (∀ (j : J) (hj : B j ∈ L), ev ⟨B j, hj⟩ = F j) ∧
      (∀ (a : 𝓞 E) (h : L) (h' : ρ a (h : W) ∈ L), ev ⟨_, h'⟩ = ρX a (ev h)) := by
  have hc : ∀ h ∈ L, ∀ i, B.repr h i ∈ R := by
    intro h hh i
    rw [hL, mem_span_basis_iff (A := R) B h] at hh
    obtain ⟨r, hr⟩ := hh i
    rw [← hr]
    exact r.2
  have hB : ∀ j, B j ∈ L := fun j => hL ▸ Submodule.subset_span ⟨j, rfl⟩
  let cd : L → J → R := fun h i => ⟨B.repr (h : W) i, hc _ h.2 i⟩
  let m : 𝓞 E → Matrix J J R := fun a i j => cd ⟨ρ a (B j), hst a _ (hB j)⟩ i
  have hm : ∀ a, R.subtype.mapMatrix (m a) = LinearMap.toMatrixAlgEquiv B (ρ a) := by
    intro a
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrixAlgEquiv_apply]
    rfl
  have hinj : Function.Injective (R.subtype.mapMatrix (m := J)) := by
    intro x y hxy
    ext i j
    have := congrFun (congrFun hxy i) j
    simpa using this
  let mr : 𝓞 E →+* Matrix J J R :=
    { toFun := m
      map_one' := hinj (by rw [hm, map_one, map_one, map_one])
      map_zero' := hinj (by rw [hm, map_zero, map_zero, map_zero])
      map_mul' := fun a b => hinj (by rw [map_mul, hm, hm, hm, map_mul, map_mul])
      map_add' := fun a b => hinj (by rw [map_add, hm, hm, hm, map_add, map_add]) }
  let ρX : 𝓞 E →+* Module.End C X :=
    ((Matrix.toLinAlgEquiv F).toRingEquiv.toRingHom.comp ψ.mapMatrix).comp mr
  have hρX : ∀ a j, ρX a (F j) = ∑ i, ψ (m a i j) • F i := by
    intro a j
    simp [ρX, mr, Matrix.toLinAlgEquiv_self]
  let ev : L →ₛₗ[ψ] X :=
    { toFun := fun h => ∑ i, ψ (cd h i) • F i
      map_add' := fun x y => by
        have : ∀ i, cd (x + y) i = cd x i + cd y i := fun i => Subtype.ext (by simp [cd])
        simp [this, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        have : ∀ i, cd (r • x) i = r * cd x i := fun i => Subtype.ext (by
          simp only [cd, Submodule.coe_smul]
          rw [← algebraMap_smul Ω r (x : W), map_smul]
          simp [Subring.coe_mul]
          rfl)
        simp [this, mul_smul, Finset.smul_sum] }
  have hev : ∀ h, ev h = ∑ i, ψ (cd h i) • F i := fun _ => rfl
  have hco : ∀ (h : L) (i : J) (r : R), B.repr (h : W) i = r → F.repr (ev h) i = ψ r := by
    intro h i r hr
    have : cd h i = r := Subtype.ext hr
    simp [hev, this, Finsupp.single_apply]
  refine ⟨ρX, ev, hco, ?_, ?_⟩
  · intro j hj
    apply F.repr.injective
    ext i
    by_cases hij : i = j
    · subst hij
      rw [hco _ i 1 (by simp), F.repr_self]
      simp
    · rw [hco _ i 0 (by simp [Finsupp.single_apply, Ne.symm hij]), F.repr_self]
      simp [Finsupp.single_apply, Ne.symm hij]
  · intro a h h'
    have key : ∀ i, cd ⟨_, h'⟩ i = ∑ j, m a i j * cd h j := by
      intro i
      apply Subtype.ext
      have := congrFun (LinearMap.toMatrix_mulVec_repr B B (ρ a) (h : W)) i
      simp only [Matrix.mulVec, dotProduct] at this
      simp only [cd, m, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul]
      simpa [LinearMap.toMatrix_apply] using this.symm
    rw [hev, hev, map_sum]
    simp only [map_smul, hρX, key, map_sum, map_mul, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
