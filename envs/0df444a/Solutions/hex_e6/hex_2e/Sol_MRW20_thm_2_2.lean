-- Prove2me | solution 1 for MRW20.thm_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T14:58:46.647252+00:00
-- url     : https://prove2.me/submissions/ea649638-4100-49c0-b43b-f47e29fcb1b8

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Definitions.hex_0e.hex_19.Def_SchoenfliesCurveCore
import Definitions.hex_a8.hex_bd.Def_Schoenflies_CrosscutCells
import Theorems.hex_d3.hex_ac.Thm_JordanCurve_jordan_curve_theorem

/-!
# The Jordan curve theorem for loops parametrized on `[0, 1]`

From the Jordan curve theorem for continuous injective maps of the unit circle into the plane
we derive the separation statement for a loop `f : ℝ → ℝ²` that is continuous on `[0, 1]`, closed
(`f 0 = f 1`) and injective on `[0, 1)`. The two complementary regions of the reference theorem are
identified with the bounded and the unbounded component of the complement of the curve.
-/

namespace JordanLoop

open Set Metric

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The isometry `ℂ ≃ ℝ²` maps the unit circle into the unit sphere. -/
theorem repr_mem_sphere (z : Circle) :
    Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hz : (z : ℂ) ∈ sphere (0 : ℂ) 1 := z.2
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.mp hz

/-- The inverse isometry `ℝ² ≃ ℂ` maps the unit sphere into the unit circle. -/
theorem repr_symm_mem_unitSphere (y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Complex.orthonormalBasisOneI.repr.symm (y : EuclideanSpace ℝ (Fin 2)) ∈
      Submonoid.unitSphere ℂ := by
  show _ ∈ sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact norm_eq_of_mem_sphere y

/-- The unit circle of `ℂ` is homeomorphic to the unit sphere of the Euclidean plane,
via the isometry `ℂ ≃ ℝ²` given by the orthonormal basis `1, i`. -/
noncomputable def circleHomeoSphere : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), repr_mem_sphere z⟩
  invFun y := (⟨Complex.orthonormalBasisOneI.repr.symm (y : EuclideanSpace ℝ (Fin 2)),
    repr_symm_mem_unitSphere y⟩ : Submonoid.unitSphere ℂ)
  left_inv z := Circle.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply (z : ℂ))
  right_inv y := Subtype.ext
    (Complex.orthonormalBasisOneI.repr.apply_symm_apply (y : EuclideanSpace ℝ (Fin 2)))
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
      fun z => repr_mem_sphere z
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
      fun y => repr_symm_mem_unitSphere y

/-- A map injective on `[0, 1)` descends to an injective map on `ℝ / ℤ`. -/
theorem liftIco_injective {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hinj : InjOn f (Ico 0 1)) :
    Function.Injective (AddCircle.liftIco (1 : ℝ) 0 f) := by
  intro x y hxy
  have hx := (AddCircle.equivIco 1 0 x).2
  have hy := (AddCircle.equivIco 1 0 y).2
  have h : (AddCircle.equivIco 1 0 x : ℝ) = AddCircle.equivIco 1 0 y :=
    hinj (by simpa using hx) (by simpa using hy) hxy
  exact (AddCircle.equivIco 1 0).injective (Subtype.ext h)

/-- For a closed loop, the descended map on `ℝ / ℤ` has the same image as `f` on `[0, 1]`. -/
theorem range_liftIco {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hclose : f 0 = f 1) :
    range (AddCircle.liftIco (1 : ℝ) 0 f) = f '' Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hx := (AddCircle.equivIco 1 0 x).2
    exact ⟨_, Ico_subset_Icc_self (by simpa using hx), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [AddCircle.liftIco_coe_apply (show (0 : ℝ) ∈ Ico 0 (0 + 1) by simp), h1]
      exact hclose
    · exact ⟨(t : AddCircle (1 : ℝ)),
        AddCircle.liftIco_coe_apply (show t ∈ Ico 0 (0 + 1) by simp [ht.1, h1])⟩

/-- **Jordan curve theorem for loops on `[0, 1]`.** A loop in the plane, continuous on
`[0, 1]`, closed, and injective on `[0, 1)`, separates the plane into a bounded and an
unbounded connected open region, each having the curve as its frontier. -/
theorem jordan_separation_of_loop
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (hcont : ContinuousOn f (Icc 0 1)) (hclose : f 0 = f 1)
    (hinj : InjOn f (Ico 0 1)) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ IsOpen V ∧ IsConnected U ∧
      IsConnected V ∧ Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (f '' Icc 0 1)ᶜ ∧
      frontier U = f '' Icc 0 1 ∧ frontier V = f '' Icc 0 1 := by
  let h : AddCircle (1 : ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (AddCircle.homeomorphCircle one_ne_zero).trans circleHomeoSphere
  have hLc : Continuous (AddCircle.liftIco (1 : ℝ) 0 f) :=
    AddCircle.liftIco_continuous (by simpa using hclose) (by simpa using hcont)
  have hγc : Continuous (AddCircle.liftIco (1 : ℝ) 0 f ∘ h.symm) :=
    hLc.comp h.symm.continuous
  have hγi : Function.Injective (AddCircle.liftIco (1 : ℝ) 0 f ∘ h.symm) :=
    (liftIco_injective hinj).comp h.symm.injective
  have hγr : range (AddCircle.liftIco (1 : ℝ) 0 f ∘ h.symm) = f '' Icc 0 1 := by
    rw [h.symm.surjective.range_comp, range_liftIco hclose]
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hUb, hVb, hUV, hcov, hfU, hfV⟩ :=
    JordanCurve.jordan_curve_theorem _ hγc hγi
  rw [hγr] at hcov hfU hfV
  exact ⟨U, V, hUo, hVo, hUc, hVc, hUb, hVb, hUV, hcov, hfU, hfV⟩

/-- If `F` is covered by two disjoint open sets `U` and `V` and `U` is preconnected, then
`U` is the connected component in `F` of each of its points. -/
theorem connectedComponentIn_eq_of_cover {X : Type*} [TopologicalSpace X] {F U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V) (hUc : IsPreconnected U) (hUV : Disjoint U V)
    (hcov : U ∪ V = F) {x : X} (hx : x ∈ U) : connectedComponentIn F x = U := by
  subst hcov
  have hxF : x ∈ U ∪ V := Or.inl hx
  apply Subset.antisymm
  · rcases isPreconnected_connectedComponentIn.subset_or_subset hUo hVo hUV
        (connectedComponentIn_subset _ x) with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn hxF)) (hUV.notMem_of_mem_left hx)
  · exact hUc.subset_connectedComponentIn hx subset_union_left

/-- **Inside and outside as components.** If the complement of `C` is the disjoint union of
two connected open sets `U` (bounded) and `V` (unbounded), then `U` is the set of points
off `C` whose component in `Cᶜ` is bounded, and `V` the set of points off `C` whose
component is unbounded. -/
theorem inside_outside_eq {C U V : Set (EuclideanSpace ℝ (Fin 2))}
    (hUo : IsOpen U) (hVo : IsOpen V) (hUc : IsConnected U) (hVc : IsConnected V)
    (hUb : Bornology.IsBounded U) (hVb : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcov : U ∪ V = Cᶜ) :
    {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)} = U ∧
      {x | x ∉ C ∧ ¬ Bornology.IsBounded (connectedComponentIn Cᶜ x)} = V := by
  have hU : ∀ x ∈ U, connectedComponentIn Cᶜ x = U := fun x hx =>
    connectedComponentIn_eq_of_cover hUo hVo hUc.isPreconnected hUV hcov hx
  have hV : ∀ x ∈ V, connectedComponentIn Cᶜ x = V := fun x hx =>
    connectedComponentIn_eq_of_cover hVo hUo hVc.isPreconnected hUV.symm
      (union_comm V U ▸ hcov) hx
  have hmem : ∀ x, x ∉ C → x ∈ U ∨ x ∈ V := fun x hx => by
    have : x ∈ U ∪ V := hcov ▸ hx
    exact this
  have hUC : ∀ x ∈ U, x ∉ C := fun x hx => by
    have : x ∈ Cᶜ := hcov ▸ Or.inl hx
    exact this
  have hVC : ∀ x ∈ V, x ∉ C := fun x hx => by
    have : x ∈ Cᶜ := hcov ▸ Or.inr hx
    exact this
  constructor
  · ext x
    refine ⟨fun ⟨hxC, hb⟩ => ?_, fun hx => ⟨hUC x hx, by rw [hU x hx]; exact hUb⟩⟩
    rcases hmem x hxC with hx | hx
    · exact hx
    · exact (hVb (by rw [← hV x hx]; exact hb)).elim
  · ext x
    refine ⟨fun ⟨hxC, hb⟩ => ?_, fun hx => ⟨hVC x hx, by rw [hV x hx]; exact hVb⟩⟩
    rcases hmem x hxC with hx | hx
    · exact (hb (by rw [hU x hx]; exact hUb)).elim
    · exact hx

end JordanLoop

theorem solution {C : Set Schoenflies.Plane} (hC : Schoenflies.IsJordanCurve C) :
    Schoenflies.IsSeparating C := by
  obtain ⟨f, hf, hfC⟩ := hC
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hUb, hVb, hUV, hcov, hfU, hfV⟩ :=
    JordanLoop.jordan_separation_of_loop f hf.continuousOn hf.closes hf.injOn
  subst hfC
  obtain ⟨hin, hout⟩ := JordanLoop.inside_outside_eq hUo hVo hUc hVc hUb hVb hUV hcov
  exact ⟨⟨f, hf, rfl⟩, by rw [Schoenflies.inside]; exact hin ▸ hUc,
    by rw [Schoenflies.outside]; exact hout ▸ hVc,
    by rw [Schoenflies.inside, hin]; exact hfU, by rw [Schoenflies.outside, hout]; exact hfV⟩
