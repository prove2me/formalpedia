-- Prove2me | solution 1 for APSCounting893.Main.field_zero_fiber_cardinality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:37:27.77477+00:00
-- url     : https://prove2.me/submissions/90c4f346-1cee-4b0c-ad5e-25128cf7fe63

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Theorems.hex_ec.hex_db.Thm_APSCounting893_Main_field_image_hypersurface_relation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.FieldGeometry

lemma normalization_zero_fiber_finite {K : Type} [Field K] (F : ReducedMap K) (c : Affine K F.n)
    (hc : IsNormalization (imageClosure F.F) c) : (zeroFiber F c).Finite := by
  classical
  obtain ⟨d,hd,a,ha⟩ := hc.2.2.2 (Fin.last F.n)
  let p : Polynomial K := Polynomial.X^d +
    ∑ i : Fin d,Polynomial.C (MvPolynomial.eval (0 : Affine K F.n) (a i)) *
      Polynomial.X^i.val
  have hTerm (i : Fin d) :
      (Polynomial.C (MvPolynomial.eval (0 : Affine K F.n) (a i)) *
        Polynomial.X^i.val).coeff d = 0 := by
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Nat.ne_of_lt i.isLt,Ne.symm (Nat.ne_of_lt i.isLt)]
  have hSum : (∑ i : Fin d,Polynomial.C (MvPolynomial.eval (0 : Affine K F.n) (a i)) *
      Polynomial.X^i.val).coeff d=0 := by
    rw [Polynomial.finsetSum_coeff]
    simp only [hTerm,Finset.sum_const_zero]
  have hpCoeff : p.coeff d=1 := by
    simp only [p,Polynomial.coeff_add,Polynomial.coeff_X_pow,ite_true,hSum,add_zero]
  have hp : p ≠ 0 := by
    intro hz
    simpa [hz] using hpCoeff
  have hRoot (y : Affine K (F.n+1)) (hy : y ∈ zeroFiber F c) :
      p.IsRoot (y (Fin.last F.n)) := by
    have h := ha y hy.1
    change y (Fin.last F.n)^d +
      ∑ i : Fin d,MvPolynomial.eval (normalization c y) (a i) *
        y (Fin.last F.n)^i.val = 0 at h
    rw [hy.2] at h
    simpa only [Polynomial.IsRoot,p,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] using h
  have hFiniteImage : ((fun y : Affine K (F.n+1) => y (Fin.last F.n)) ''
      zeroFiber F c).Finite := by
    apply (p.finite_setOf_isRoot hp).subset
    rintro z ⟨y,hy,rfl⟩
    exact hRoot y hy
  apply Set.Finite.of_finite_image hFiniteImage
  intro y hy z hz hlast
  funext j
  refine Fin.lastCases hlast (fun i => ?_) j
  have hY := congrFun hy.2 i
  have hZ := congrFun hz.2 i
  simp only [normalization,normalizationPolynomials,evaluate,MvPolynomial.eval_sub,
    MvPolynomial.eval_X,MvPolynomial.eval_mul,MvPolynomial.eval_C,Pi.zero_apply] at hY hZ
  exact (sub_eq_zero.mp hY).trans
    ((congrArg (fun t : K => c i*t) hlast).trans (sub_eq_zero.mp hZ).symm)

end APSCounting893.Main.FieldGeometry
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_substitution_natDegree {R : Type} [CommRing R] {n : ℕ}
    (f : Fin n → Polynomial R) (D : ℕ) (hD : ∀ i,(f i).natDegree ≤ D)
    (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.eval₂Hom Polynomial.C f p).natDegree ≤ D*p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [MvPolynomial.eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_C,zero_add]
  rw [Finsupp.prod_pow]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _=>
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hD i))))
  rw [←Finset.sum_mul]
  simpa [Finsupp.sum_fintype,Nat.mul_comm] using Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree he)
end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

lemma field_zero_fiber_last_injective {K : Type} [Field K]
    (F : FieldGeometry.ReducedMap K) (c : Affine K F.n) :
    Set.InjOn (fun y : Affine K (F.n+1) => y (Fin.last F.n))
      (FieldGeometry.zeroFiber F c) := by
  intro y hy z hz hlast
  funext j
  refine Fin.lastCases hlast (fun i => ?_) j
  have hY := congrFun hy.2 i
  have hZ := congrFun hz.2 i
  simp only [FieldGeometry.normalization,FieldGeometry.normalizationPolynomials,evaluate,
    eval_sub,eval_X,eval_mul,eval_C,Pi.zero_apply] at hY hZ
  exact (sub_eq_zero.mp hY).trans
    ((congrArg (fun t : K => c i*t) hlast).trans (sub_eq_zero.mp hZ).symm)

lemma field_zero_fiber_cardinality_proof
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (c : Affine K F.n)
    (hc : FieldGeometry.IsNormalization (imageClosure F.F) c) :
    ∃ S : Finset (Affine K (F.n+1)),
      (S : Set _) = FieldGeometry.zeroFiber F c ∧ S.card ≤ F.d ^ F.n := by
  classical
  obtain ⟨p, hp, hpD, hpBound, hRel, hIdeal⟩ := field_image_hypersurface_relation K F
  let curve : K → Affine K (F.n+1) :=
    fun u => Fin.lastCases u (fun i => c i * u)
  let cp : Fin (F.n+1) → Polynomial K :=
    Fin.lastCases Polynomial.X (fun i => Polynomial.C (c i) * Polynomial.X)
  let q : Polynomial K := eval₂Hom Polynomial.C cp p
  have hEval (u : K) : q.eval u = eval (curve u) p := by
    have hHom : (Polynomial.evalRingHom u).comp (eval₂Hom Polynomial.C cp) =
        eval (curve u) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · intro j
        induction j using Fin.lastCases with
        | last => simp [cp, curve]
        | cast i => simp [cp, curve]
    exact RingHom.congr_fun hHom p
  have hCurveNorm (u : K) : FieldGeometry.normalization c (curve u) = 0 := by
    funext i
    simp [FieldGeometry.normalization, FieldGeometry.normalizationPolynomials, evaluate, curve]
  have hCurveInj : Function.Injective curve := by
    intro a b h
    have h' := congrFun h (Fin.last F.n)
    simpa only [curve, Fin.lastCases_last] using h'
  have hClosed : zeroLocus K (vanishingIdeal K (imageClosure F.F)) = imageClosure F.F := by
    change zeroLocus K (vanishingIdeal K (RSCapacity.zClosure _)) = RSCapacity.zClosure _
    rw [vanishingIdeal_zClosure]
    rfl
  have hq : q ≠ 0 := by
    intro hq
    have hAll : Set.range curve ⊆ FieldGeometry.zeroFiber F c := by
      rintro y ⟨u, rfl⟩
      refine ⟨?_, hCurveNorm u⟩
      rw [← hClosed, hIdeal, zeroLocus_span]
      intro a ha
      have ha' : a = p := Set.mem_singleton_iff.mp ha
      subst a
      change eval (curve u) p = 0
      rw [← hEval, hq, Polynomial.eval_zero]
    exact (Set.infinite_range_of_injective hCurveInj)
      ((FieldGeometry.normalization_zero_fiber_finite F c hc).subset hAll)
  have hDegree : q.natDegree ≤ F.d ^ F.n := by
    have hcp : ∀ j, (cp j).natDegree ≤ 1 := by
      intro j
      induction j using Fin.lastCases with
      | last => simp [cp]
      | cast i => simpa only [cp, Fin.lastCases_castSucc] using
          (Polynomial.natDegree_mul_le (p := Polynomial.C (c i)) (q := Polynomial.X)).trans (by simp)
    exact ((polynomial_substitution_natDegree cp 1 hcp p).trans
      (by simpa using hpBound))
  let hf := FieldGeometry.normalization_zero_fiber_finite F c hc
  let S : Finset (Affine K (F.n+1)) := hf.toFinset
  have hS : (S : Set _) = FieldGeometry.zeroFiber F c := by
    exact Set.Finite.coe_toFinset hf
  have hRoots : ∀ y ∈ S, q.IsRoot (y (Fin.last F.n)) := by
    intro y hy
    have hyF : y ∈ FieldGeometry.zeroFiber F c := by rw [← hS]; exact hy
    have hCurve : curve (y (Fin.last F.n)) = y := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [curve]
      · have h := congrFun hyF.2 i
        simp only [FieldGeometry.normalization,FieldGeometry.normalizationPolynomials,evaluate,
          eval_sub,eval_X,eval_mul,eval_C,Pi.zero_apply] at h
        simpa only [curve, Fin.lastCases_castSucc] using (sub_eq_zero.mp h).symm
    have hpVan : eval y p = 0 := by
      have hpMem : p ∈ vanishingIdeal K (imageClosure F.F) := by
        rw [hIdeal]
        exact Ideal.subset_span (Set.mem_singleton p)
      exact hpMem y hyF.1
    change q.eval _ = 0
    rw [hEval, hCurve, hpVan]
  let Z := S.image (fun y => y (Fin.last F.n))
  have hCard : Z.card = S.card := Finset.card_image_iff.mpr
    (fun y hy z hz h => field_zero_fiber_last_injective F c
      (by rw [← hS]; exact hy) (by rw [← hS]; exact hz) h)
  have hZRoots : Z.val ⊆ q.roots := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    exact (Polynomial.mem_roots hq).mpr (hRoots y hy)
  refine ⟨S, hS, ?_⟩
  rw [← hCard]
  exact (Polynomial.card_le_degree_of_subset_roots hZRoots).trans hDegree
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open MvPolynomial
theorem solution
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (c : Affine K F.n)
    (hc : FieldGeometry.IsNormalization (imageClosure F.F) c) :
    ∃ S : Finset (Affine K (F.n+1)),
      (S : Set _) = FieldGeometry.zeroFiber F c ∧ S.card ≤ F.d ^ F.n := by
  exact field_zero_fiber_cardinality_proof K F c hc

