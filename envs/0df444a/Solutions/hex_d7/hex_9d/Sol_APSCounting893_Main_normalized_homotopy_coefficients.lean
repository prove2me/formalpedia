-- Prove2me | solution 1 for APSCounting893.Main.normalized_homotopy_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:58.151133+00:00
-- url     : https://prove2.me/submissions/090867a0-3b9b-4f7f-bec6-4f40dae6844b

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.Polynomial.Eval.Defs
import Theorems.hex_4c.hex_06.Thm_APSCounting893_Main_inverse_jacobian_normalization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftPolynomial_coefficient_map {K L σ : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.map f (shiftPolynomial r p)=shiftPolynomial (fun i=>f (r i)) (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simpa [shiftPolynomial,map_mul,map_add] using
      (congrArg (fun a=>a*(MvPolynomial.X j+MvPolynomial.C (f (r j)))) hp)
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftScalePolynomialSystem_coefficient_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    MvPolynomial.map f (shiftScalePolynomialSystem H r B i)=
      shiftScalePolynomialSystem (fun j=>MvPolynomial.map f (H j)) (fun j=>f (r j))
        (Matrix.of (fun i j=>f (B i j))) i := by
  simp only [shiftScalePolynomialSystem,map_sum,map_mul,MvPolynomial.map_C,
    shiftPolynomial_coefficient_map,Matrix.of_apply]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma homotopy_polynomial_specialization {K σ : Type} [CommRing K]
    (G F : MvPolynomial σ K) :
    MvPolynomial.map (Polynomial.evalRingHom (0 : K))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C G+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C F)=G := by
  have hComp : (Polynomial.evalRingHom (0 : K)).comp Polynomial.C=RingHom.id K := by
    ext a
    simp
  simp [MvPolynomial.map_map,hComp,MvPolynomial.map_id]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_homotopy_coefficients_proof {K : Type} [Field K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    (∀ i,Polynomial.eval 0 ((Q i).coeff 0)=0) ∧
      ∀ i k,Polynomial.eval 0 ((Q i).coeff (Finsupp.single k 1))=if i=k then 1 else 0 := by
  classical
  dsimp only
  let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
  let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun i=>
    (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
  let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
  let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
  let f : Polynomial K →+* K:=Polynomial.evalRingHom 0
  have hMap (i : Fin n) : MvPolynomial.map f (Q i)=shiftScalePolynomialSystem G r J⁻¹ i := by
    rw [shiftScalePolynomialSystem_coefficient_map]
    have hH : (fun j=>MvPolynomial.map f (H j))=G:=funext (fun j=>homotopy_polynomial_specialization (G j) (F j))
    have hR : (fun j=>f (Polynomial.C (r j)))=r:=by funext j;simp [f]
    have hB : Matrix.of (fun i j=>f (B i j))=J⁻¹:=by ext i j;simp [B,f]
    rw [hH,hR,hB]
  have hNorm:=inverse_jacobian_normalization G r hRoot hDet
  constructor
  · intro i
    change f ((Q i).coeff 0)=0
    rw [←MvPolynomial.coeff_map,hMap]
    exact hNorm.1 i
  · intro i k
    change f ((Q i).coeff (Finsupp.single k 1))=if i=k then 1 else 0
    rw [←MvPolynomial.coeff_map,hMap]
    exact hNorm.2.1 i k
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution {K : Type} [Field K] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (G j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (G i)))
    let H : Fin n → MvPolynomial (Fin n) (Polynomial K):=fun i=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
    let B : Matrix (Fin n) (Fin n) (Polynomial K):=Matrix.of (fun i j=>Polynomial.C (J⁻¹ i j))
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j)) B
    (∀ i,Polynomial.eval 0 ((Q i).coeff 0)=0) ∧
      ∀ i k,Polynomial.eval 0 ((Q i).coeff (Finsupp.single k 1))=if i=k then 1 else 0 := by
  exact normalized_homotopy_coefficients_proof G F r hRoot hDet
