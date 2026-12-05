-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:25:45.866378+00:00
-- url     : https://prove2.me/submissions/989bac04-4c89-4586-b7c1-d6d4c3828b3a

import Mathlib
import Definitions.hex_93.hex_16.Def_WeilConjectures_Etale_CurveMuHeavy1
import Definitions.hex_e1.hex_e0.Def_WeilConjectures_PoincareDuality_AcycLocalAffineCurveHeavy
import Theorems.hex_06.hex_a9.Thm_WeilConjectures_PoincareDuality_AffineCurve_exists_place_not_point

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_of_integral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Quotient

variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
  [IsIntegral U] [CompactSpace U] (d : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d]
  [Algebra (RatFunc K) U.functionField] [FiniteDimensional (RatFunc K) U.functionField]

theorem openClass_surjective : Function.Surjective (openClass d) :=
  (H1Gm_equiv d).surjective.comp
    ((QuotientAddGroup.mk'_surjective _).comp (globalDivEquiv d).symm.surjective)

variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ X) [IsOpenImmersion j]

end Quotient

section Boundary

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

end Boundary

end WeilConjectures.PoincareDuality.OpenDivisors
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.OpenDivisors

namespace WeilConjectures.PoincareDuality.AffineCurve

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] {U : Scheme.{0}} [IsIntegral U] [IsAffine U]
  (d : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]

section Pic

variable [Algebra (RatFunc k) U.functionField] [FiniteDimensional (RatFunc k) U.functionField]

theorem picRes_surjective : Function.Surjective (picRes d) := by
  letI := ffAlg d
  intro y
  obtain ⟨E, rfl⟩ := openClass_surjective d y
  refine ⟨QuotientAddGroup.mk (Finsupp.mapDomain (placeOf d) E), ?_⟩
  change openClass d (res d _) = _
  congr 1
  exact Finsupp.comapDomain_mapDomain _ (placeOf_injective' d) E

theorem picRes_placeClass (v : letI := ffAlg d; Place k U.functionField)
    (hv : ∀ x : Points d, placeOf d x ≠ v) :
    letI := ffAlg d
    picRes d (Curve.placeClass v) = 0 := by
  classical
  letI := ffAlg d
  change openClass d (res d (Finsupp.single v 1)) = 0
  have h : res d (Finsupp.single v 1) = 0 := by
    ext x
    rw [res_apply, Finsupp.single_eq_of_ne (hv x)]
    rfl
  rw [h, map_zero]

include d in

theorem affinePic_nsmul_surjective (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := (Gm U).H 1) n) := by
  letI := ffAlg d
  haveI := hasPrincipalDivisors_ff d
  haveI := WeilConjectures.isCurveOver_functionField d
  obtain ⟨v, hv⟩ := exists_place_not_point d
  intro y
  obtain ⟨P, rfl⟩ := picRes_surjective d y
  let B := Curve.placeClass v
  have hB : Curve.picDeg k U.functionField B = 1 :=
    Curve.picDeg_placeClass _ (AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed _)
  have hz : Curve.picDeg k U.functionField (P - Curve.picDeg k U.functionField P • B) = 0 := by
    rw [map_sub, map_zsmul, hB]
    simp
  obtain ⟨z, hz'⟩ := (Curve.mem_range_toPic _).mpr hz
  obtain ⟨w, hw⟩ := HigherDirectImage.Curve.pic0_divisible_of_natCast_ne_zero d n (NeZero.ne n) hn z
  refine ⟨picRes d (Curve.toPic k U.functionField w), ?_⟩
  rw [nsmulAddMonoidHom_apply, ← map_nsmul, ← map_nsmul, hw, hz', map_sub,
    map_zsmul, picRes_placeClass d v hv, smul_zero, sub_zero]

end Pic

include d in

/-- Cohomology of an integral affine curve vanishes in degree at least 2 -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (ν v : ℕ)
    (hv : 2 ≤ v) : Subsingleton (Hfin ℓ U ν v) := by
  obtain ⟨A, hA⟩ := exists_finiteDimensional_ratFunc d
  letI := A
  haveI := hA
  let n := ℓ ^ (ν + 1)
  haveI : NeZero n := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hn : (n : k) ≠ 0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  haveI : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  have e := hIso (constIsoMu d n hζ) v
  suffices h : Subsingleton ((mu U n).H v) from e.toEquiv.subsingleton
  obtain ⟨q, rfl⟩ : ∃ q, v = q + 2 := ⟨v - 2, by omega⟩
  rcases q with _ | q
  · have hsurj := affinePic_nsmul_surjective d n hn
    have htop : (nsmulAddMonoidHom (α := (Gm U).H 1) n).range = ⊤ :=
      AddMonoidHom.range_eq_top.mpr hsurj
    haveI : Subsingleton ((Gm U).H 1 ⧸ (nsmulAddMonoidHom (α := (Gm U).H 1) n).range) := by
      have zero : ∀ y : (Gm U).H 1 ⧸ (nsmulAddMonoidHom (α := (Gm U).H 1) n).range, y = 0 := by
        intro y
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact (QuotientAddGroup.eq_zero_iff a).2 (by rw [htop]; trivial)
      exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩
    exact (H2mu_equiv d n hn).symm.toEquiv.subsingleton
  · exact H_mu_subsingleton d n hn q

end WeilConjectures.PoincareDuality.AffineCurve
end

end
