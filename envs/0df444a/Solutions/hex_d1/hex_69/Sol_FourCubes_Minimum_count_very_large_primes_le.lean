-- Prove2me | solution 1 for FourCubes.Minimum.count_very_large_primes_le
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:02:01.58838+00:00
-- url     : https://prove2.me/submissions/9a85b1c9-b9a7-4f2a-b9fd-3610585d4ed0

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Theorems.hex_0c.hex_2f.Thm_IntegerBoxSieve_EliminationCertificate_dvd_eval_eliminant
import Theorems.hex_15.hex_00.Thm_IntegerBoxSieve_card_largePrime_fiber_le
import Theorems.hex_91.hex_f0.Thm_IntegerBoxSieve_exists_eliminationCertificate
import Theorems.hex_6d.hex_0e.Thm_IntegerBoxSieve_natAbs_eval_le_sum_coeff_mul_pow
import Theorems.hex_91.hex_cd.Thm_IntegerBoxSieve_zero_boxCount_mul_le

set_option autoImplicit false


section



namespace IntegerBoxSieve



private theorem mem_box {σ : Type*} [Fintype σ] {s : σ → ℤ} {N : ℕ} :
    s ∈ box σ N ↔ ∀ i, -(N : ℤ) ≤ s i ∧ s i ≤ (N : ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]

private theorem card_box (σ : Type*) [Fintype σ] (N : ℕ) :
    (box σ N).card = (2*N+1)^Fintype.card σ := by
  classical
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [box,h]



private theorem boxCount_eq_filter_card {σ : Type*} [Fintype σ] (P : (σ → ℤ) → Prop) (N : ℕ) :
    boxCount P N = (@Finset.filter _ P (Classical.decPred _) (box σ N)).card := by
  unfold boxCount
  rfl





















end IntegerBoxSieve

end

section



namespace IntegerBoxSieve

open MvPolynomial



@[simp] private theorem shearEquiv_X_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    shearEquiv c (X 0) = X 0 := by simp [shearEquiv]

@[simp] private theorem shearEquiv_X_succ {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    shearEquiv c (X i.succ) = X i.succ + C (c i) * X 0 := by simp [shearEquiv]









/-- Evaluating the sheared univariate polynomial is evaluation at the
corresponding point in the original coordinates. -/
private theorem shearedPolynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) (u : Fin n → R) (t : R) :
    ((shearedPolynomial c f).map (eval u)).eval t =
      f.eval (Fin.cases t (fun i => u i + c i*t)) := by
  let φ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (eval u)).comp (shearedPolynomial c).toRingHom)
  have he : φ = eval (Fin.cases t (fun i => u i + c i*t)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,shearedPolynomial,shearEquiv,finSuccEquiv_apply]
    · intro i
      cases i using Fin.cases <;> simp [φ,shearedPolynomial,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
        finSuccEquiv_apply R n (C (c _))]
  exact RingHom.congr_fun he f





end IntegerBoxSieve

end

section


namespace FourCubes.Minimum

open MvPolynomial IntegerBoxSieve



private theorem map_test_rename {R : Type*} [CommRing R] (g : ℤ →+* R)
    (P : MvPolynomial TestVariable ℤ) :
    map g (rename testVariableEquiv P) = rename testVariableEquiv (map g P) :=
  map_rename g testVariableEquiv P

private theorem certificate_for_test_polynomials
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    Nonempty (EliminationCertificate (fun j => rename testVariableEquiv (H j)) 0) := by
  let e := renameEquiv ℚ testVariableEquiv
  apply exists_eliminationCertificate
  · exact (map_ne_zero_iff _ (rename_injective _ testVariableEquiv.injective)).mpr hzero
  · intro d h
    have hdiv (j : Fin 4) : e.symm d ∣ map (algebraMap ℤ ℚ) (H j) := by
      have hj := h j
      rw [map_test_rename] at hj
      have he := map_dvd e.symm hj
      change e.symm d ∣ e.symm (e (map (algebraMap ℤ ℚ) (H j))) at he
      simpa only [AlgEquiv.symm_apply_apply] using he
    simpa only [AlgEquiv.apply_symm_apply] using (hcoprime _ hdiv).map e





set_option maxHeartbeats 900000 in
/-- The primes larger than the side length contribute at most a fixed
constant times the fourteenth power of the side length. -/
theorem _root_.solution
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    ∃ C N₀ : ℕ, ∀ N ≥ N₀,
      minimumBoxCount (fun s => ∃ p : ℕ, 2*N+1 < p ∧ p.Prime ∧
        ∀ j, (p : ℤ) ∣ (H j).eval s) N ≤ C*(2*N+1)^14 := by
  classical
  obtain ⟨C₀⟩ := certificate_for_test_polynomials H hzero hcoprime
  let c := C₀.direction
  let E := C₀.eliminant
  let A := shearedPolynomial c (rename testVariableEquiv (H 0))
  let K : ℕ := 1 + ∑ i, (c i).natAbs
  let S : ℕ := ∑ m ∈ E.support, (E.coeff m).natAbs
  let k := E.totalDegree+1
  let C := (E.totalDegree + k*A.natDegree)*K^14
  refine ⟨C, max 1 (max (S*K^E.totalDegree) C₀.leadingConstant.natAbs),fun N hN => ?_⟩
  let R := K*N
  let U := IntegerBoxSieve.box (Fin 14) R
  let U₀ := @Finset.filter _ (fun u => E.eval u = 0) (Classical.decPred _) U
  let U₁ := @Finset.filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) U
  let T := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let F (u : Fin 14 → ℤ) := A.map (eval u)
  let Fiber (u : Fin 14 → ℤ) : Finset ℤ := @Finset.filter _ (fun t =>
    ∃ p : ℕ, 2*N < p ∧ p.Prime ∧ (p : ℤ) ∣ E.eval u ∧ (p : ℤ) ∣ (F u).eval t)
    (Classical.decPred _) T
  let Bundle (u : Fin 14 → ℤ) := (Fiber u).map ⟨fun t => (u,t), fun _ _ h => (Prod.mk.inj h).2⟩
  let e := (Equiv.arrowCongr testVariableEquiv (Equiv.refl ℤ)).trans (shearAssignment c)
  have hK : 1 ≤ K := by simp [K]
  have hNR : N ≤ R := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hT : T.card = 2*N+1 := by
    rw [show T = Finset.Icc (-(N : ℤ)) (N : ℤ) from rfl,Int.card_Icc]
    omega
  have hNa : C₀.leadingConstant.natAbs ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : 0 < N := (le_max_left _ _).trans hN
  have hNs : S*K^E.totalDegree ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hcoord {x : ℤ} {B : ℕ} (h₀ : -(B : ℤ) ≤ x) (h₁ : x ≤ B) : x.natAbs ≤ B := by
    rcases Int.natAbs_eq x with h | h <;> omega
  have hu (u : Fin 14 → ℤ) (h : u ∈ U) (i : Fin 14) : (u i).natAbs ≤ R :=
    hcoord (IntegerBoxSieve.mem_box.mp h i).1 (IntegerBoxSieve.mem_box.mp h i).2
  have hF (u : Fin 14 → ℤ) : (F u).leadingCoeff = C₀.leadingConstant := by
    have ha : (eval u) A.leadingCoeff ≠ 0 := by
      rw [show A.leadingCoeff = MvPolynomial.C C₀.leadingConstant from C₀.leadingCoeff_eq,eval_C]
      exact C₀.leadingConstant_ne
    change (A.map (eval u)).leadingCoeff = _
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ ha,
      show A.leadingCoeff = MvPolynomial.C C₀.leadingConstant from C₀.leadingCoeff_eq,eval_C]
  have hBundle (u : Fin 14 → ℤ) (h : u ∈ U₁) : (Bundle u).card ≤ k*A.natDegree := by
    have ⟨hU,hE⟩ : u ∈ U ∧ E.eval u ≠ 0 :=
      (@Finset.mem_filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) _ _).mp h
    have hR' : R+1 ≤ K*(N+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have hgrowth : (E.eval u).natAbs ≤ (N+1)^k := by
      calc
        _ ≤ S*(R+1)^E.totalDegree := natAbs_eval_le_sum_coeff_mul_pow E u R (hu u hU)
        _ ≤ S*(K*(N+1))^E.totalDegree := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR' _)
        _ = (S*K^E.totalDegree)*(N+1)^E.totalDegree := by rw [mul_pow,mul_assoc]
        _ ≤ _ := by
          rw [show k = E.totalDegree+1 from rfl, pow_succ,mul_comm ((N+1)^E.totalDegree)]
          exact Nat.mul_le_mul_right _ (hNs.trans (Nat.le_succ _))
    have hf := card_largePrime_fiber_le (F u) (E.eval u) N k hNpos hE hgrowth
      (show (F u).leadingCoeff.natAbs ≤ 2*N by rw [hF]; omega)
      (show (F u).leadingCoeff ≠ 0 by rw [hF]; exact C₀.leadingConstant_ne)
    have hdeg : (F u).natDegree ≤ A.natDegree := Polynomial.natDegree_map_le
    rw [show (Bundle u).card = (Fiber u).card from Finset.card_map _]
    exact hf.trans (Nat.mul_le_mul_left _ hdeg)
  have hcount : minimumBoxCount (fun s => ∃ p : ℕ, 2*N+1 < p ∧ p.Prime ∧
        ∀ j, (p : ℤ) ∣ (H j).eval s) N ≤ ((U₀ ×ˢ T) ∪ U₁.biUnion Bundle).card := by
    unfold minimumBoxCount
    apply Finset.card_le_card_of_injOn e _ e.injective.injOn
    intro s hs
    obtain ⟨hs,p,hp,hprime,hd⟩ := Finset.mem_filter.mp hs
    have hs' (i : TestVariable) : -(N : ℤ) ≤ s i ∧ s i ≤ N := by
      simp only [minimumIntegerBox,Fintype.mem_piFinset,Finset.mem_Icc] at hs
      exact hs i
    let x := s ∘ testVariableEquiv.symm
    let u := (e s).1
    let t := (e s).2
    have ht : t ∈ T := Finset.mem_Icc.mpr (hs' (testVariableEquiv.symm 0))
    have hu' : u ∈ U := by
      apply IntegerBoxSieve.mem_box.mpr
      intro i
      have hx (j : Fin 15) : (x j).natAbs ≤ N := hcoord (hs' _).1 (hs' _).2
      have hc : (c i).natAbs ≤ ∑ j, (c j).natAbs :=
        Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have huci : (u i).natAbs ≤ R := by
        change (x i.succ - c i * x 0).natAbs ≤ R
        rw [sub_eq_add_neg]
        calc
          _ ≤ (x i.succ).natAbs + (-(c i*x 0)).natAbs := Int.natAbs_add_le _ _
          _ ≤ N+(∑ j, (c j).natAbs)*N := by
            rw [Int.natAbs_neg,Int.natAbs_mul]
            exact Nat.add_le_add (hx _) (Nat.mul_le_mul hc (hx _))
          _ = R := by rw [show R = (1+∑ j, (c j).natAbs)*N from rfl,Nat.add_mul,Nat.one_mul]
      rcases Int.natAbs_eq (u i) with h | h <;> omega
    by_cases he : E.eval u = 0
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_product.mpr
        ⟨(@Finset.mem_filter _ (fun u => E.eval u = 0) (Classical.decPred _) _ _).mpr ⟨hu',he⟩,ht⟩)
    · have hpnt : Fin.cases t (fun i => u i + c i*t) = x := (shearAssignment c).left_inv x
      have hdiv (j : Fin 4) : (p : ℤ) ∣
          (rename testVariableEquiv (H j)).eval (Fin.cases t (fun i => u i + c i*t)) := by
        rw [hpnt,eval_rename]
        simpa [x,Function.comp_def] using hd j
      have htF : t ∈ Fiber u := by
        have hdt : (p : ℤ) ∣ (F u).eval t := by
          change (p : ℤ) ∣ ((shearedPolynomial c (rename testVariableEquiv (H 0))).map (eval u)).eval t
          rw [shearedPolynomial_eval]
          exact hdiv 0
        have hdE := C₀.dvd_eval_eliminant u t (p : ℤ) hdiv
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨ht,p,by omega,hprime,hdE,hdt⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨u,(@Finset.mem_filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) _ _).mpr ⟨hu',he⟩,
          Finset.mem_map.mpr ⟨t,htF,rfl⟩⟩))
  have hU₀ : U₀.card*(2*R+1) ≤ E.totalDegree*(2*R+1)^14 := by
    simpa only [U₀,U,boxCount_eq_filter_card] using zero_boxCount_mul_le E C₀.eliminant_ne R
  have hU₁ : U₁.card ≤ (2*R+1)^14 := by
    have hc : U₁.card ≤ U.card := Finset.card_le_card fun u hu' =>
      (@Finset.mem_filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) _ _).mp hu' |>.1
    simpa only [U,card_box,Fintype.card_fin] using hc
  calc
    _ ≤ ((U₀ ×ˢ T) ∪ U₁.biUnion Bundle).card := hcount
    _ ≤ U₀.card*(2*N+1) + U₁.card*(k*A.natDegree) := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_product,hT]
      exact Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ hBundle) _
    _ ≤ (E.totalDegree+k*A.natDegree)*(2*R+1)^14 := by
      rw [Nat.add_mul E.totalDegree (k*A.natDegree) ((2*R+1)^14)]
      have hside : 2*N+1 ≤ 2*R+1 := by omega
      exact Nat.add_le_add ((Nat.mul_le_mul_left _ hside).trans hU₀)
        (Nat.mul_le_mul_right _ hU₁ |>.trans_eq (Nat.mul_comm _ _))
    _ ≤ C*(2*N+1)^14 := by
      have hRL : 2*R+1 ≤ K*(2*N+1) := by
        calc
          2*R+1 = K*(2*N)+1 := by dsimp only [R]; ac_rfl
          _ ≤ K*(2*N)+K := Nat.add_le_add_left hK _
          _ = K*(2*N+1) := by rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mul_le_mul_left (E.totalDegree+k*A.natDegree) (Nat.pow_le_pow_left hRL 14)
      simpa only [C,mul_pow,mul_assoc] using this





end FourCubes.Minimum

end
