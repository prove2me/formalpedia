-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.OpenDivisors.openHfin_two_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:29:58.657072+00:00
-- url     : https://prove2.me/submissions/c7ed79ed-fc48-42ce-b191-526671cb20fa

import Mathlib
import Definitions.hex_93.hex_16.Def_WeilConjectures_Etale_CurveMuHeavy1
import Theorems.hex_cf.hex_c4.Thm_WeilConjectures_PoincareDuality_OpenDivisors_boundaryPoint
import Theorems.hex_8c.hex_be.Thm_WeilConjectures_PoincareDuality_OpenDivisors_picOpen_placeClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.OpenDivisors.openHfin_two_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace.Twist

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Points

variable {K : Type} [Field K] {X U : Scheme.{0}} (c : X ⟶ Spec (.of K))
  (j : U ⟶ X) [IsOpenImmersion j]

theorem restrict_surjective : Function.Surjective (restrict c j) :=
  fun D => ⟨Finsupp.mapDomain (point c j) D, Finsupp.comapDomain_mapDomain (point c j) (point_injective c j) D⟩

end Points

section Orders

variable {K : Type} [Field K] [IsAlgClosed K] {X U : Scheme.{0}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

variable [SmoothOfRelativeDimension 1 (j ≫ c)]

end Orders

section Divisor

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]

variable {U : Scheme.{0}} [IsIntegral U] [CompactSpace U] (j : U ⟶ X)
  [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)]

end Divisor

end WeilConjectures.PoincareDuality.OpenDivisors
end

end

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

private def divisorOpen [SmoothOfRelativeDimension 1 (j ≫ c)] :
    letI := ffAlg c
    Divisor K X.functionField →+ (Gm U).H 1 :=
  letI := ffAlg c
  (openClass (j ≫ c)).comp ((restrict c j).comp (Finsupp.domCongr (placeEquiv c).symm).toAddMonoidHom)

theorem picOpen_surjective [SmoothOfRelativeDimension 1 (j ≫ c)] :
    Function.Surjective (picOpen c j) := by
  letI := ffAlg c
  have h := (openClass_surjective (j ≫ c)).comp
    ((restrict_surjective c j).comp (Finsupp.domCongr (placeEquiv c).symm).surjective)
  intro y
  obtain ⟨D, hD⟩ := h y
  exact ⟨QuotientAddGroup.mk D, hD⟩

theorem openPic_nsmul_surjective [SmoothOfRelativeDimension 1 (j ≫ c)]
    (x : Points c) (hx : ∀ u, point c j u ≠ x)
    (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := (Gm U).H 1) n) := by
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  haveI := WeilConjectures.isCurveOver_functionField c
  intro y
  obtain ⟨P, rfl⟩ := picOpen_surjective c j y
  let B := Curve.placeClass (placeOf c x)
  have hB : Curve.picDeg K X.functionField B = 1 :=
    Curve.picDeg_placeClass _ (AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed _)
  have hz : Curve.picDeg K X.functionField (P - Curve.picDeg K X.functionField P • B) = 0 := by
    rw [map_sub, map_zsmul, hB]
    simp
  obtain ⟨z, hz'⟩ := (Curve.mem_range_toPic _).mpr hz
  obtain ⟨w, hw⟩ := HigherDirectImage.Curve.pic0_divisible_of_natCast_ne_zero c n (NeZero.ne n) hn z
  refine ⟨picOpen c j (Curve.toPic K X.functionField w), ?_⟩
  rw [nsmulAddMonoidHom_apply, ← map_nsmul, ← map_nsmul, hw, hz', map_sub,
    map_zsmul, picOpen_placeClass c j x hx, smul_zero, sub_zero]

end Quotient

section Boundary

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

include c in
/-- H² of an open curve vanishes -/
theorem _root_.solution [Nonempty (openCompl i).toScheme] [Nonempty Z]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Subsingleton (Hfin ℓ (openCompl i).toScheme ν 2) := by
  let U := (openCompl i).toScheme
  let j := jCompl i
  let d := j ≫ c
  haveI : IsIntegral U := isIntegral_of_isOpenImmersion j
  haveI := isLocallyNoetherian_of_curve c
  haveI := compactSpace_of_isProper c
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  haveI : SmoothOfRelativeDimension 1 d := inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))
  obtain ⟨x, hx⟩ := boundaryPoint c i
  obtain ⟨A, hA⟩ := exists_finiteDimensional_ratFunc d
  letI := A
  letI := hA
  let n := ℓ ^ (ν + 1)
  haveI : NeZero n := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hn : (n : K) ≠ 0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  haveI : NeZero (n : K) := ⟨hn⟩
  have hsurj := openPic_nsmul_surjective c j x hx n hn
  have htop : (nsmulAddMonoidHom (α := (Gm U).H 1) n).range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr hsurj
  haveI : Subsingleton ((Gm U).H 1 ⧸ (nsmulAddMonoidHom (α := (Gm U).H 1) n).range) := by
    have zero : ∀ y : (Gm U).H 1 ⧸ (nsmulAddMonoidHom (α := (Gm U).H 1) n).range, y = 0 := by
      intro y
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (QuotientAddGroup.eq_zero_iff a).2 (by rw [htop]; trivial)
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  exact ((hIso (constIsoMu d n hζ) 2).trans (H2mu_equiv d n hn).symm).toEquiv.subsingleton

end Boundary

end WeilConjectures.PoincareDuality.OpenDivisors
end

end
