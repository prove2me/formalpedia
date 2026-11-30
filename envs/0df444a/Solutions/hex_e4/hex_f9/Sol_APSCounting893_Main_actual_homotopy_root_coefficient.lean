-- Prove2me | solution 1 for APSCounting893.Main.actual_homotopy_root_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:21:20.949023+00:00
-- url     : https://prove2.me/submissions/b002790a-50da-42a6-94fe-8cd2e610aa76

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
import Theorems.hex_d7.hex_9d.Thm_APSCounting893_Main_normalized_homotopy_coefficients
import Theorems.hex_29.hex_7b.Thm_APSCounting893_Main_normalized_implicit_root_coefficient_formula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftPolynomial_pderiv {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    MvPolynomial.pderiv i (shiftPolynomial r p)=shiftPolynomial r (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [shiftPolynomial] at *
    change MvPolynomial.pderiv i ((MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) p)=
      (MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) (MvPolynomial.pderiv i p) at hp
    obtain rfl|h:=eq_or_ne j i
    · simp [hp,Derivation.leibniz,smul_eq_mul]
    · simp [hp,Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne h]
lemma eval_zero_shiftPolynomial {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (fun _=>0) (shiftPolynomial r p)=MvPolynomial.eval r p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>simpa [shiftPolynomial,map_mul] using congrArg (fun a=>a*r j) hp
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_zero_eq_eval_zero {K σ : Type} [CommRing K] (p : MvPolynomial σ K) :
    p.coeff 0=MvPolynomial.eval (fun _=>0) p := by
  simpa only [MvPolynomial.eval_zero'] using (show p.coeff 0=MvPolynomial.constantCoeff p from rfl)
lemma coefficient_single_eq_eval_zero_pderiv {K σ : Type} [CommRing K]
    (p : MvPolynomial σ K) (i : σ) :
    p.coeff (Finsupp.single i 1)=MvPolynomial.eval (fun _=>0) (MvPolynomial.pderiv i p) := by
  classical
  rw [←coefficient_zero_eq_eval_zero,MvPolynomial.coeff_pderiv]
  simp
lemma shiftPolynomial_constant_coefficient {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    (shiftPolynomial r p).coeff 0=MvPolynomial.eval r p := by
  rw [coefficient_zero_eq_eval_zero,eval_zero_shiftPolynomial]
lemma shiftPolynomial_linear_coefficient {K σ : Type} [CommRing K]
    (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    (shiftPolynomial r p).coeff (Finsupp.single i 1)=MvPolynomial.eval r (MvPolynomial.pderiv i p) := by
  rw [coefficient_single_eq_eval_zero_pderiv,shiftPolynomial_pderiv,eval_zero_shiftPolynomial]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
lemma polynomialAtParameter_pderiv_succ {K : Type} [CommRing K] {n : ℕ} (p : Polynomial K) (i : Fin n) :
    MvPolynomial.pderiv i.succ (polynomialAtParameter n p)=0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,hp,hq,add_zero]
  | monomial k a=>
    simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
    simp [Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero i))]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma aeval_shiftPolynomial {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S]
    (r : σ → R) (x : σ → S) (p : MvPolynomial σ R) :
    MvPolynomial.aeval x (shiftPolynomial r p)=
      MvPolynomial.aeval (fun j=>x j+algebraMap R S (r j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>
    simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simpa [shiftPolynomial,map_mul] using
      congrArg (fun a=>a*(x j+algebraMap R S (r j))) hp

lemma polynomialAtParameter_aeval {R : Type} [CommRing R] {n : ℕ}
    (rho : Fin n → PowerSeries R) (p : Polynomial R) :
    MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (polynomialAtParameter n p)=
      algebraMap (Polynomial R) (PowerSeries R) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,hp,hq]
  | monomial k a=>
    simp [polynomialAtParameter,Polynomial.eval₂_monomial,
      PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,PowerSeries.monomial_eq_C_mul_X_pow]

lemma flattenPolynomialParameter_aeval {R : Type} [CommRing R] {n : ℕ}
    (rho : Fin n → PowerSeries R) (p : MvPolynomial (Fin n) (Polynomial R)) :
    MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (flattenPolynomialParameter p)=
      MvPolynomial.aeval rho p := by
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp only [flattenPolynomialParameter,MvPolynomial.eval₂Hom_C,MvPolynomial.aeval_C]
    exact polynomialAtParameter_aeval rho a
  | add p q hp hq=>
    simpa only [flattenPolynomialParameter,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simpa [flattenPolynomialParameter,map_mul] using congrArg (fun a=>a*rho j) hp
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma eval_zero_polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) (p : Polynomial K) :
    MvPolynomial.eval (fun _=>0) (polynomialAtParameter n p)=Polynomial.eval 0 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simpa only [map_add,Polynomial.eval_add] using congrArg₂ (·+·) hp hq
  | monomial k a=>
    simp [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
lemma flattenPolynomialParameter_eval_zero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) :
    MvPolynomial.eval (fun _=>0) (flattenPolynomialParameter p)=
      MvPolynomial.eval (fun _=>0) (MvPolynomial.map (Polynomial.evalRingHom (0 : K)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simpa only [flattenPolynomialParameter,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C,
      MvPolynomial.eval_C,Polynomial.coe_evalRingHom] using eval_zero_polynomialAtParameter n a
  | add p q hp hq=>simpa only [flattenPolynomialParameter,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>simp [flattenPolynomialParameter,map_mul]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma flattenPolynomialParameter_pderiv {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (i : Fin n) :
    MvPolynomial.pderiv i.succ (flattenPolynomialParameter p)=
      flattenPolynomialParameter (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>simpa only [flattenPolynomialParameter,MvPolynomial.eval₂Hom_C,MvPolynomial.pderiv_C,
      map_zero] using polynomialAtParameter_pderiv_succ a i
  | add p q hp hq=>simpa only [flattenPolynomialParameter,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [flattenPolynomialParameter] at *
    change MvPolynomial.pderiv i.succ (MvPolynomial.eval₂ (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p)=
      MvPolynomial.eval₂ (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) (MvPolynomial.pderiv i p) at hp
    obtain rfl|h:=eq_or_ne j i
    · simp [hp,Derivation.leibniz,smul_eq_mul]
    · simp [hp,Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne h,Fin.succ_inj,Pi.single_apply,h]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma flattenPolynomialParameter_constant_coefficient {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) :
    (flattenPolynomialParameter p).coeff 0=Polynomial.eval 0 (p.coeff 0) := by
  rw [coefficient_zero_eq_eval_zero,flattenPolynomialParameter_eval_zero,←coefficient_zero_eq_eval_zero,
    MvPolynomial.coeff_map]
  rfl
lemma flattenPolynomialParameter_linear_coefficient {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (i : Fin n) :
    (flattenPolynomialParameter p).coeff (Finsupp.single i.succ 1)=
      Polynomial.eval 0 (p.coeff (Finsupp.single i 1)) := by
  rw [coefficient_single_eq_eval_zero_pderiv,flattenPolynomialParameter_pderiv,
    flattenPolynomialParameter_eval_zero,←MvPolynomial.pderiv_map,
    ←coefficient_single_eq_eval_zero_pderiv,MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma flattened_homotopy_normalization {K : Type} [Field K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    (∀ i,(flattenPolynomialParameter (Q i)).coeff 0=0) ∧
      ∀ i k,(flattenPolynomialParameter (Q i)).coeff (Finsupp.single k.succ 1)=if i=k then 1 else 0 := by
  obtain ⟨hConst,hLinear⟩:=normalized_homotopy_coefficients G F r hRoot hDet
  dsimp only at *
  constructor
  · intro i
    rw [flattenPolynomialParameter_constant_coefficient]
    exact hConst i
  · intro i k
    rw [flattenPolynomialParameter_linear_coefficient]
    exact hLinear i k
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma actual_homotopy_root_coefficient_proof {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hZero : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0)
    (rho : Fin n → PowerSeries K)
    (hConst : ∀ j,PowerSeries.constantCoeff (rho j)=r j)
    (hRoot : ∀ j,MvPolynomial.aeval rho
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j))=0)
    (i : Fin n) (N : ℕ) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    let P : Fin n → MvPolynomial (Fin (n+1)) K:=fun j=>flattenPolynomialParameter (Q j)
    PowerSeries.coeff N (rho i)=
      (if N=0 then r i else 0)+
      ∑ b : Fin n → Fin (2*N+1),
        if (∑ j : Fin n,(b j).val) ≤ 2*N then
          (-1 : K)^(∑ j : Fin n,(b j).val)*
            (MvPolynomial.X i.succ*
              (∏ j : Fin n,(P j-MvPolynomial.X j.succ)^((b j).val))*
              (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (P a))).det).coeff
              (Finsupp.single 0 N+
                (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                  (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
        else 0 := by
  classical
  let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
  let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun j=>
    (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
  let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
  let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
  let P : Fin n → MvPolynomial (Fin (n+1)) K:=fun j=>flattenPolynomialParameter (Q j)
  let beta : Fin n → PowerSeries K:=fun j=>rho j-PowerSeries.C (r j)
  have hBetaConst : ∀ j,PowerSeries.constantCoeff (beta j)=0 := by
    intro j
    simp [beta,hConst]
  have hShift : (fun j=>beta j+algebraMap (Polynomial K) (PowerSeries K) (Polynomial.C (r j)))=rho := by
    funext j
    simp [beta,PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id]
  have hBetaRoot : ∀ j,MvPolynomial.aeval (Fin.cases PowerSeries.X beta) (P j)=0 := by
    intro j
    rw [show P j=flattenPolynomialParameter (Q j) from rfl,flattenPolynomialParameter_aeval]
    simp only [Q,shiftScalePolynomialSystem,map_sum,map_mul,MvPolynomial.aeval_C,
      aeval_shiftPolynomial,hShift]
    change (∑ k : Fin n,algebraMap (Polynomial K) (PowerSeries K) (B j k)*
      MvPolynomial.aeval rho (H k))=0
    simp only [H,hRoot,mul_zero,Finset.sum_const_zero]
  obtain ⟨hPZero,hPJac⟩:=flattened_homotopy_normalization G F r hZero hDet
  have hCoeff:=normalized_implicit_root_coefficient_formula P hPZero hPJac beta hBetaConst hBetaRoot i N
  have hRho : rho i=PowerSeries.C (r i)+beta i := by simp [beta]
  dsimp only
  rw [hRho,map_add,PowerSeries.coeff_C,hCoeff]
end APSCounting893.Main
end Component_8

open APSCounting893.Main
theorem solution {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hZero : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0)
    (rho : Fin n → PowerSeries K)
    (hConst : ∀ j,PowerSeries.constantCoeff (rho j)=r j)
    (hRoot : ∀ j,MvPolynomial.aeval rho
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j))=0)
    (i : Fin n) (N : ℕ) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    let P : Fin n → MvPolynomial (Fin (n+1)) K:=fun j=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (fun k : Fin n=>MvPolynomial.X k.succ) (Q j)
    PowerSeries.coeff N (rho i)=
      (if N=0 then r i else 0)+
      ∑ b : Fin n → Fin (2*N+1),
        if (∑ j : Fin n,(b j).val) ≤ 2*N then
          (-1 : K)^(∑ j : Fin n,(b j).val)*
            (MvPolynomial.X i.succ*
              (∏ j : Fin n,(P j-MvPolynomial.X j.succ)^((b j).val))*
              (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (P a))).det).coeff
              (Finsupp.single 0 N+
                (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                  (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
        else 0 := by
  exact actual_homotopy_root_coefficient_proof G F r hZero hDet rho hConst hRoot i N
