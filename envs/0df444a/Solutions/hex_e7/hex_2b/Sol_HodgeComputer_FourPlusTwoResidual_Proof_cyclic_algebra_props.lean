-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:57:46.770096+00:00
-- url     : https://prove2.me/submissions/98127e26-222b-4491-aecb-9c8db3f9f2f8

import Definitions.hex_51.hex_a3.Def_HodgeComputerFPT_Cyclic_Algebra

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

namespace CubicExt

section RingProofs

variable {A : Type u} [CommRing A] {h : A}

lemma uElem_sq : (uElem (h := h)) ^ 2 = ⟨0, 0, 1⟩ := by
  rw [sq]; ext <;> simp

lemma uElem_cube : (uElem (h := h)) ^ 3 = -algebraMap A (CubicExt h) h := by
  rw [pow_succ, uElem_sq]; ext <;> simp

lemma uElem_cube_add_h : (uElem (h := h)) ^ 3 + algebraMap A (CubicExt h) h = 0 := by
  rw [uElem_cube, neg_add_cancel]

lemma mk_eq_decomp (x : CubicExt h) :
    x = algebraMap A (CubicExt h) x.p0 +
        algebraMap A (CubicExt h) x.p1 * uElem +
        algebraMap A (CubicExt h) x.p2 * uElem ^ 2 := by
  rw [uElem_sq]
  ext <;> simp

lemma ofBase_injective : Function.Injective (algebraMap A (CubicExt h)) := fun _ _ hab =>
  congrArg CubicExt.p0 hab

lemma isSMulRegular_ofBase {a : A} (ha : IsSMulRegular A a) :
    IsSMulRegular (CubicExt h) (algebraMap A (CubicExt h) a) := by
  intro x y hxy
  ext
  · exact ha (by simpa using congrArg CubicExt.p0 hxy)
  · exact ha (by simpa using congrArg CubicExt.p1 hxy)
  · exact ha (by simpa using congrArg CubicExt.p2 hxy)

end RingProofs

section AlgProofs

variable {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A] {h : A}

lemma deckAut_comp_deckAut_comp_deckAut (ζ : K) (hζ : ζ ^ 3 = 1) :
    ((deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
      ((deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
        (deckAut (K := K) (h := h) ζ hζ).toAlgHom)) = AlgHom.id K (CubicExt h) := by
  ext x
  · rfl
  · change ζ • (ζ • (ζ • x.p1)) = x.p1
    rw [smul_smul, smul_smul, show ζ * ζ * ζ = ζ ^ 3 by ring, hζ, one_smul]
  · change ζ ^ 2 • (ζ ^ 2 • (ζ ^ 2 • x.p2)) = x.p2
    rw [smul_smul, smul_smul, show ζ ^ 2 * ζ ^ 2 * ζ ^ 2 = (ζ ^ 3) ^ 2 by ring,
        hζ, one_pow, one_smul]

lemma map_comp_deckAut {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B)
    (ζ : K) (hζ : ζ ^ 3 = 1) :
    (map (h := h) f).comp (deckAut ζ hζ).toAlgHom =
      (deckAut ζ hζ).toAlgHom.comp (map (h := h) f) := by
  ext x <;> simp [map, deckAut]

lemma isLocalization_map_of_isLocalization {B : Type u} [CommRing B] [Algebra K B]
    (M : Submonoid A) (f : A →ₐ[K] B)
    (hL : @IsLocalization A _ M B _ f.toRingHom.toAlgebra) :
    @IsLocalization (CubicExt h) _ (M.map (ofBase (K := K) (h := h)).toMonoidHom)
      (CubicExt (f h)) _ (map f).toRingHom.toAlgebra := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsLocalization M B := hL
  let _ : Algebra (CubicExt h) (CubicExt (f h)) := (map f).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨m, hm⟩ : M)
    refine isUnit_iff_exists_inv.mpr ⟨ofBase (K := K) (h := f h) ((u⁻¹ : Bˣ) : B), ?_⟩
    change map f (ofBase (K := K) m) * ofBase (K := K) ((u⁻¹ : Bˣ) : B) = 1
    rw [map_ofBase, ← map_mul]
    have hmul : f m * ((u⁻¹ : Bˣ) : B) = 1 := by
      have : f m = (u : B) := hu.symm
      rw [this, Units.mul_inv]
    rw [hmul, map_one]
  · intro y
    obtain ⟨⟨a0, s0⟩, h0⟩ := IsLocalization.surj M y.p0
    obtain ⟨⟨a1, s1⟩, h1⟩ := IsLocalization.surj M y.p1
    obtain ⟨⟨a2, s2⟩, h2⟩ := IsLocalization.surj M y.p2
    let s : M := s0 * s1 * s2
    refine ⟨⟨⟨a0 * (s1 : A) * (s2 : A), a1 * (s0 : A) * (s2 : A), a2 * (s0 : A) * (s1 : A)⟩,
      ⟨ofBase (K := K) (s : A), ⟨s, s.2, rfl⟩⟩⟩, ?_⟩
    change y * map f (ofBase (K := K) (s : A)) = map f _
    rw [map_ofBase]
    ext
    · change y.p0 * f (s0 * s1 * s2) - f h * (y.p1 * 0 + y.p2 * 0) = f (a0 * s1 * s2)
      simp only [map_mul, mul_zero, add_zero, sub_zero]
      have h0' : y.p0 * f s0 = f a0 := h0
      calc y.p0 * (f s0 * f s1 * f s2) = (y.p0 * f s0) * f s1 * f s2 := by ring
        _ = f a0 * f s1 * f s2 := by rw [h0']
    · change y.p0 * 0 + y.p1 * f (s0 * s1 * s2) - f h * (y.p2 * 0) = f (a1 * s0 * s2)
      simp only [map_mul, mul_zero, zero_add, sub_zero]
      have h1' : y.p1 * f s1 = f a1 := h1
      calc y.p1 * (f s0 * f s1 * f s2) = (y.p1 * f s1) * f s0 * f s2 := by ring
        _ = f a1 * f s0 * f s2 := by rw [h1']
    · change y.p0 * 0 + y.p1 * 0 + y.p2 * f (s0 * s1 * s2) = f (a2 * s0 * s1)
      simp only [map_mul, mul_zero, zero_add]
      have h2' : y.p2 * f s2 = f a2 := h2
      calc y.p2 * (f s0 * f s1 * f s2) = (y.p2 * f s2) * f s0 * f s1 := by ring
        _ = f a2 * f s0 * f s1 := by rw [h2']
  · intro x y hxy
    have h0 : f x.p0 = f y.p0 := congrArg CubicExt.p0 hxy
    have h1 : f x.p1 = f y.p1 := congrArg CubicExt.p1 hxy
    have h2 : f x.p2 = f y.p2 := congrArg CubicExt.p2 hxy
    obtain ⟨c0, hc0⟩ := IsLocalization.exists_of_eq (M := M) (S := B) h0
    obtain ⟨c1, hc1⟩ := IsLocalization.exists_of_eq (M := M) (S := B) h1
    obtain ⟨c2, hc2⟩ := IsLocalization.exists_of_eq (M := M) (S := B) h2
    refine ⟨⟨ofBase (K := K) (c0 * c1 * c2 : A), ⟨c0 * c1 * c2, (c0 * c1 * c2).2, rfl⟩⟩, ?_⟩
    ext
    · change (c0 * c1 * c2 : A) * x.p0 - h * (0 * x.p2 + 0 * x.p1) =
        (c0 * c1 * c2 : A) * y.p0 - h * (0 * y.p2 + 0 * y.p1)
      simp only [zero_mul, add_zero, mul_zero, sub_zero]
      calc (c0 : A) * (c1 : A) * (c2 : A) * x.p0 = (c1 : A) * (c2 : A) * ((c0 : A) * x.p0) := by ring
        _ = (c1 : A) * (c2 : A) * ((c0 : A) * y.p0) := by rw [hc0]
        _ = (c0 : A) * (c1 : A) * (c2 : A) * y.p0 := by ring
    · change (c0 * c1 * c2 : A) * x.p1 + 0 * x.p0 - h * (0 * x.p2) =
        (c0 * c1 * c2 : A) * y.p1 + 0 * y.p0 - h * (0 * y.p2)
      simp only [zero_mul, add_zero, mul_zero, sub_zero]
      calc (c0 : A) * (c1 : A) * (c2 : A) * x.p1 = (c0 : A) * (c2 : A) * ((c1 : A) * x.p1) := by ring
        _ = (c0 : A) * (c2 : A) * ((c1 : A) * y.p1) := by rw [hc1]
        _ = (c0 : A) * (c1 : A) * (c2 : A) * y.p1 := by ring
    · change (c0 * c1 * c2 : A) * x.p2 + 0 * x.p1 + 0 * x.p0 =
        (c0 * c1 * c2 : A) * y.p2 + 0 * y.p1 + 0 * y.p0
      simp only [zero_mul, add_zero]
      calc (c0 : A) * (c1 : A) * (c2 : A) * x.p2 = (c0 : A) * (c1 : A) * ((c2 : A) * x.p2) := by ring
        _ = (c0 : A) * (c1 : A) * ((c2 : A) * y.p2) := by rw [hc2]
        _ = (c0 : A) * (c1 : A) * (c2 : A) * y.p2 := by ring

end AlgProofs

end CubicExt

section InteriorProofs

variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]

section SuperDualProof
attribute [local instance] superDualAlgA0

lemma contractionLift_fst (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    (contractionLift φ x).fst = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes]
    exact superDualMap0_fst a
  | ι ω =>
    dsimp only [contractionLift]
    rw [ExteriorAlgebra.lift_ι_apply]; rfl
  | add x y hx hy => rw [map_add, DeRhamSuperDual.add_fst, hx, hy]
  | mul x y hx hy => rw [map_mul, DeRhamSuperDual.mul_fst, hx, hy]

end SuperDualProof

lemma interiorContraction_mul (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    interiorContraction φ (x * y) =
      interiorContraction φ x * y + deRhamParity K A x * interiorContraction φ y := by
  change (contractionLift φ (x * y)).snd = _
  rw [map_mul, DeRhamSuperDual.mul_snd, contractionLift_fst, contractionLift_fst]
  rfl

lemma interiorContraction_parity (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (deRhamParity K A x) = -deRhamParity K A (interiorContraction φ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, interiorContraction_algebraMap, map_zero, neg_zero]
  | ι ω =>
    rw [deRhamParity_ι, map_neg, interiorContraction_ι, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | mul x y hx hy =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
        deRhamParity_apply_self, hx, hy]
    simp only [neg_mul, mul_neg]; abel

lemma interiorContraction_comp_self (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (interiorContraction φ x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [interiorContraction_algebraMap, map_zero]
  | ι ω => rw [interiorContraction_ι, interiorContraction_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy =>
    rw [interiorContraction_mul, map_add, interiorContraction_mul, interiorContraction_mul,
        hx, hy, zero_mul, mul_zero, zero_add, add_zero, interiorContraction_parity,
        neg_mul, add_neg_cancel]

lemma interiorContraction_mem_exteriorPower_zero (φ : KaehlerDifferential K A →ₗ[A] A)
    {x : DeRhamAlg K A} (hx : x ∈ ⋀[A]^0 (KaehlerDifferential K A)) :
    interiorContraction φ x = 0 := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A 0] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
    have h1 : (1 : DeRhamAlg K A) = algebraMap A (DeRhamAlg K A) 1 := by simp
    rw [h1, interiorContraction_algebraMap]
  · simp
  · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro a u _ hu; rw [map_smul, hu, smul_zero]

private lemma interiorContraction_ιMulti_mem (φ : KaehlerDifferential K A →ₗ[A] A)
    (p : ℕ) (v : Fin (p + 1) → KaehlerDifferential K A) :
    interiorContraction φ (ExteriorAlgebra.ιMulti A (p + 1) v) ∈
      ⋀[A]^p (KaehlerDifferential K A) := by
  induction p with
  | zero =>
    have hv : ExteriorAlgebra.ιMulti A 1 v = ExteriorAlgebra.ι A (v 0) := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [hv, interiorContraction_ι, Algebra.algebraMap_eq_smul_one]
    have h1 : (1 : DeRhamAlg K A) ∈ ⋀[A]^0 (KaehlerDifferential K A) := by
      have : (1 : DeRhamAlg K A) = ExteriorAlgebra.ιMulti A 0 Fin.elim0 := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [this]; exact ExteriorAlgebra.ιMulti_range A 0 (Set.mem_range_self _)
    exact Submodule.smul_mem _ (φ (v 0)) h1
  | succ k ih =>
    have hsucc : ExteriorAlgebra.ιMulti A (k + 2) v =
        ExteriorAlgebra.ι A (v 0) * ExteriorAlgebra.ιMulti A (k + 1) (Fin.tail v) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [hsucc, interiorContraction_mul, interiorContraction_ι, deRhamParity_ι]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ (φ (v 0))
        (ExteriorAlgebra.ιMulti_range A (k + 1) (Set.mem_range_self _))
    · have h1 : -ExteriorAlgebra.ι A (v 0) ∈ ⋀[A]^1 (KaehlerDifferential K A) :=
        Submodule.neg_mem _ (by simp)
      have hmul := SetLike.GradedMul.mul_mem h1 (ih (Fin.tail v))
      rwa [show 1 + k = k + 1 by omega] at hmul

lemma interiorContraction_mem_exteriorPower (φ : KaehlerDifferential K A →ₗ[A] A)
    {p : ℕ} {x : DeRhamAlg K A} (hx : x ∈ ⋀[A]^(p + 1) (KaehlerDifferential K A)) :
    interiorContraction φ x ∈ ⋀[A]^p (KaehlerDifferential K A) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree A (p + 1)] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact interiorContraction_ιMulti_mem φ p v
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro a u _ hu; rw [map_smul]; exact Submodule.smul_mem _ a hu

lemma lieDeriv_algebraMap (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (algebraMap A (DeRhamAlg K A) a) =
      algebraMap A (DeRhamAlg K A) (φ (KaehlerDifferential.D K A a)) := by
  rw [lieDeriv_apply, deRhamTotalDiff_algebraMap, interiorContraction_ι,
      interiorContraction_algebraMap, map_zero, add_zero]

lemma lieDeriv_ι_D (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (φ (KaehlerDifferential.D K A a))) := by
  rw [lieDeriv_apply, deRhamTotalDiff_ι_D, map_zero, zero_add, interiorContraction_ι,
      deRhamTotalDiff_algebraMap]

/-- Cartan's magic formula: `L_φ` is a degree-0 derivation of `DeRhamAlg K A`. -/
lemma lieDeriv_mul (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    lieDeriv φ (x * y) = lieDeriv φ x * y + x * lieDeriv φ y := by
  simp only [lieDeriv_apply, deRhamTotalDiff_mul, map_add, interiorContraction_mul,
    deRhamTotalDiff_parity, interiorContraction_parity, deRhamParity_apply_self,
    neg_mul, add_mul, mul_add]
  abel

/-- Universal splitting identity `x = Π(x) + ι(ω₀) * ι_φ(x)`! -/
lemma projKer_add_wedge_contraction (φ : KaehlerDifferential K A →ₗ[A] A)
    (ω₀ : KaehlerDifferential K A) (x : DeRhamAlg K A) :
    projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, interiorContraction_algebraMap, mul_zero, add_zero]
  | ι ω =>
    rw [projKer_ι, map_sub, map_smul, interiorContraction_ι, Algebra.smul_def,
        Algebra.commutes (φ ω), sub_add_cancel]
  | add x y hx hy =>
    rw [map_add, map_add, mul_add]
    calc
      projKer φ ω₀ x + projKer φ ω₀ y +
        (ExteriorAlgebra.ι A ω₀ * interiorContraction φ x +
         ExteriorAlgebra.ι A ω₀ * interiorContraction φ y)
      _ = (projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x) +
          (projKer φ ω₀ y + ExteriorAlgebra.ι A ω₀ * interiorContraction φ y) := by abel
      _ = x + y := by rw [hx, hy]
  | mul x y hx hy =>
    have hcomm : projKer φ ω₀ x * ExteriorAlgebra.ι A ω₀ =
        ExteriorAlgebra.ι A ω₀ * deRhamParity K A x := by
      have h1 := deRhamParity_mul_ι_comm K A (deRhamParity K A (projKer φ ω₀ x)) ω₀
      rw [deRhamParity_apply_self] at h1
      have h2 : deRhamParity K A (projKer φ ω₀ x) =
          deRhamParity K A x + ExteriorAlgebra.ι A ω₀ * deRhamParity K A (interiorContraction φ x) := by
        have hx' := congrArg (deRhamParity K A) hx
        rw [map_add, map_mul, deRhamParity_ι, neg_mul] at hx'
        exact eq_add_of_sub_eq (by simpa [sub_eq_add_neg] using hx')
      rw [h1, h2, mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, add_zero]
    rw [map_mul, interiorContraction_mul, mul_add]
    calc
      projKer φ ω₀ x * projKer φ ω₀ y +
        (ExteriorAlgebra.ι A ω₀ * (interiorContraction φ x * y) +
         ExteriorAlgebra.ι A ω₀ * (deRhamParity K A x * interiorContraction φ y))
      _ = projKer φ ω₀ x * projKer φ ω₀ y +
          (projKer φ ω₀ x * ExteriorAlgebra.ι A ω₀) * interiorContraction φ y +
          ExteriorAlgebra.ι A ω₀ * interiorContraction φ x * y := by
        rw [hcomm, ← mul_assoc, ← mul_assoc]; abel
      _ = projKer φ ω₀ x * (projKer φ ω₀ y + ExteriorAlgebra.ι A ω₀ * interiorContraction φ y) +
          ExteriorAlgebra.ι A ω₀ * interiorContraction φ x * y := by
        rw [mul_add, mul_assoc]
      _ = (projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x) * y := by
        rw [hy, add_mul]
      _ = x * y := by rw [hx]

lemma interiorContraction_projKer (φ : KaehlerDifferential K A →ₗ[A] A)
    (ω₀ : KaehlerDifferential K A) (hφ : φ ω₀ = 1) (x : DeRhamAlg K A) :
    interiorContraction φ (projKer φ ω₀ x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, interiorContraction_algebraMap]
  | ι ω =>
    rw [projKer_ι, interiorContraction_ι, map_sub, map_smul, hφ, smul_eq_mul, mul_one,
        sub_self, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy => rw [map_mul, interiorContraction_mul, hx, hy, zero_mul, mul_zero, add_zero]

end InteriorProofs

lemma poly3KaehlerBasis_D (K : Type u) [Field K] (p : MvPolynomial (Fin 3) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin 3) K) p =
      ∑ k : Fin 3, MvPolynomial.pderiv k p •
        KaehlerDifferential.D K (MvPolynomial (Fin 3) K) (MvPolynomial.X k) := by
  conv_lhs => rw [← (poly3KaehlerBasis K).sum_repr (KaehlerDifferential.D K (MvPolynomial (Fin 3) K) p)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [poly3KaehlerBasis_apply]
  exact congrArg (· • _) (KaehlerDifferential.mvPolynomialBasis_repr_apply K (Fin 3) p k)

end FptCyclicHomotopy

end

universe u v

theorem solution : FptCyclicHomotopy.CyclicAlgebraProp.{u, v} where
  uElem_sq := @FptCyclicHomotopy.CubicExt.uElem_sq.{u}
  uElem_cube := @FptCyclicHomotopy.CubicExt.uElem_cube.{u}
  uElem_cube_add_h := @FptCyclicHomotopy.CubicExt.uElem_cube_add_h.{u}
  mk_eq_decomp := @FptCyclicHomotopy.CubicExt.mk_eq_decomp.{u}
  ofBase_injective := @FptCyclicHomotopy.CubicExt.ofBase_injective.{u}
  isSMulRegular_ofBase := @FptCyclicHomotopy.CubicExt.isSMulRegular_ofBase.{u}
  deckAut_comp_deckAut_comp_deckAut := @FptCyclicHomotopy.CubicExt.deckAut_comp_deckAut_comp_deckAut.{u}
  map_comp_deckAut := @FptCyclicHomotopy.CubicExt.map_comp_deckAut.{u}
  isLocalization_map_of_isLocalization := @FptCyclicHomotopy.CubicExt.isLocalization_map_of_isLocalization.{u}
  interiorContraction_mul := @FptCyclicHomotopy.interiorContraction_mul.{u, v}
  interiorContraction_parity := @FptCyclicHomotopy.interiorContraction_parity.{u, v}
  interiorContraction_comp_self := @FptCyclicHomotopy.interiorContraction_comp_self.{u, v}
  interiorContraction_mem_exteriorPower_zero := @FptCyclicHomotopy.interiorContraction_mem_exteriorPower_zero.{u, v}
  interiorContraction_mem_exteriorPower := @FptCyclicHomotopy.interiorContraction_mem_exteriorPower.{u, v}
  lieDeriv_algebraMap := @FptCyclicHomotopy.lieDeriv_algebraMap.{u, v}
  lieDeriv_ι_D := @FptCyclicHomotopy.lieDeriv_ι_D.{u, v}
  lieDeriv_mul := @FptCyclicHomotopy.lieDeriv_mul.{u, v}
  projKer_add_wedge_contraction := @FptCyclicHomotopy.projKer_add_wedge_contraction.{u, v}
  interiorContraction_projKer := @FptCyclicHomotopy.interiorContraction_projKer.{u, v}
  poly3KaehlerBasis_D := @FptCyclicHomotopy.poly3KaehlerBasis_D.{u}
