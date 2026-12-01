-- Prove2me | solution 1 for APSCounting893.Main.normalized_perturbation_affine_residues
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:43:22.873956+00:00
-- url     : https://prove2.me/submissions/56a4ab74-e988-4bca-9626-d2399b386f78

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Theorems.hex_af.hex_34.Thm_APSCounting893_Main_algebraic_laurent_monomial_perturbation_lift
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma algebraic_laurent_regular_projective_ratio
    {K : Type} [Field K] (D : LaurentValuationData K) {n : ℕ}
    (v : Fin n → AlgebraicLaurentField K) (hv : v ≠ 0) :
    ∃ j : Fin n, v j ≠ 0 ∧ ∀ i, 0 ≤ D.valuation (v i / v j) := by
  classical
  have hex : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  let B := Finset.univ.filter (fun i => v i ≠ 0)
  have hB : B.Nonempty := by obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [B, hj]⟩
  obtain ⟨j, hjB, hmin⟩ := B.exists_min_image (fun i => D.valuation (v i)) hB
  have hj : v j ≠ 0 := (Finset.mem_filter.mp hjB).2
  refine ⟨j, hj, ?_⟩
  intro i
  by_cases hi : v i = 0
  · simp only [hi, zero_div, D.valuation.map_zero]
    exact le_top
  have hmi := hmin i (by simp [B, hi])
  have hq : v i / v j ≠ 0 := div_ne_zero hi hj
  have hValI : D.valuation (v i) ≠ ⊤ := (D.valuation.top_iff).not.mpr hi
  have hValJ : D.valuation (v j) ≠ ⊤ := (D.valuation.top_iff).not.mpr hj
  have hValQ : D.valuation (v i / v j) ≠ ⊤ := (D.valuation.top_iff).not.mpr hq
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hValI
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hValJ
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hValQ
  have he := D.valuation.map_mul (v i / v j) (v j)
  rw [div_mul_cancel₀ _ hj, ← ha, ← hb, ← hc, ← WithTop.coe_add] at he
  have hEq : a = c + b := WithTop.coe_inj.mp he
  rw [← ha, ← hb, WithTop.coe_le_coe] at hmi
  rw [← hc]
  exact_mod_cast (show (0 : ℚ) ≤ c by linarith)

lemma algebraic_laurent_projective_normalization
    {K : Type} [Field K] (D : LaurentValuationData K) {n : ℕ}
    (v : Fin n → AlgebraicLaurentField K) (hv : v ≠ 0) :
    ∃ (q : Fin n → D.ring) (a : AlgebraicLaurentField K), a ≠ 0 ∧
      (∀ i, (q i).val = a * v i) ∧ ∃ j, q j = 1 := by
  obtain ⟨j, hj, hreg⟩ := algebraic_laurent_regular_projective_ratio D v hv
  let q : Fin n → D.ring := fun i => ⟨v i / v j, hreg i⟩
  refine ⟨q, (v j)⁻¹, inv_ne_zero hj, ?_, j, ?_⟩
  · intro i
    change v i / v j = (v j)⁻¹ * v i
    rw [div_eq_mul_inv, mul_comm]
  · apply Subtype.ext
    change v j / v j = 1
    exact div_self hj
end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma eval_homogenize_monomial {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (z : Fin (n + 1) → K) (e : Fin n →₀ ℕ) (c : R) (d : ℕ) :
    MvPolynomial.eval₂ f z (MvPolynomial.monomial
      (Finsupp.single 0 (d - e.sum (fun _ k => k)) + e.mapDomain Fin.succ) c) =
    f c * z 0 ^ (d - e.sum (fun _ k => k)) * e.prod (fun i k => z i.succ ^ k) := by
  classical
  rw [MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_single_index (h := fun i k => z i ^ k) (pow_zero (z 0))]
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

lemma finsupp_prod_scaled {K : Type} [Field K] {n : ℕ}
    (e : Fin n →₀ ℕ) (a : K) (x : Fin n → K) :
    e.prod (fun i k => (a * x i) ^ k) =
      a ^ e.sum (fun _ k => k) * e.prod (fun i k => x i ^ k) := by
  classical
  rw [e.prod_fintype _ (fun _ => pow_zero _), e.prod_fintype _ (fun _ => pow_zero _),
    e.sum_fintype _ (fun _ => rfl)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma eval_homogenize_scaled {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (a : K) (x : Fin n → K) :
    MvPolynomial.eval₂ f (Fin.cases a (fun i => a * x i)) (homogenizeAll d p) =
      a ^ d * MvPolynomial.eval₂ f x p := by
  classical
  rw [homogenizeAll, MvPolynomial.eval₂_sum]
  conv_rhs => rw [MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_homogenize_monomial]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [finsupp_prod_scaled]
  have hedeg : e.sum (fun _ k => k) ≤ d := (MvPolynomial.le_totalDegree he).trans hd
  have hpow : a ^ (d - e.sum (fun _ k => k)) * a ^ e.sum (fun _ k => k) = a ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hedeg]
  calc
    f (p.coeff e) * a ^ (d - e.sum (fun _ k => k)) *
        (a ^ e.sum (fun _ k => k) * e.prod (fun i k => x i ^ k)) =
      (a ^ (d - e.sum (fun _ k => k)) * a ^ e.sum (fun _ k => k)) *
        (f (p.coeff e) * e.prod (fun i k => x i ^ k)) := by ring
    _ = _ := by rw [hpow]; rfl

lemma eval_homogenize_dehomogenize {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (z : Fin (n + 1) → K) (hz : z 0 ≠ 0) :
    MvPolynomial.eval₂ f z (homogenizeAll d p) =
      z 0 ^ d * MvPolynomial.eval₂ f (fun i => z i.succ / z 0) p := by
  have heq : Fin.cases (z 0) (fun i => z 0 * (z i.succ / z 0)) = z := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [hz, mul_div_cancel₀, mul_comm]
  simpa only [heq] using eval_homogenize_scaled f p d hd (z 0) (fun i => z i.succ / z 0)

end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma projectiveRepresentative_rescaling {K : Type} [Field K] {n : ℕ}
    (z : Fin n → K) (hz : z ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ projectiveRepresentative z = a • z := by
  classical
  have hS : (Finset.univ.filter (fun i : Fin n => z i ≠ 0)).Nonempty := by
    by_contra h
    apply hz
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j := (Finset.univ.filter (fun i : Fin n => z i ≠ 0)).min' hS
  have hj : z j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  refine ⟨(z j)⁻¹, inv_ne_zero hj, ?_⟩
  rw [projectiveRepresentative, dif_pos hS]
  funext i
  simp only [div_eq_mul_inv, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

lemma projectiveRepresentative_ne_zero {K : Type} [Field K] {n : ℕ}
    (z : Fin n → K) (hz : z ≠ 0) : projectiveRepresentative z ≠ 0 := by
  obtain ⟨a, ha, he⟩ := projectiveRepresentative_rescaling z hz
  rw [he]
  exact smul_ne_zero ha hz

lemma homogenizeAll_homogeneous {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (homogenizeAll d p).IsHomogeneous d := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  apply MvPolynomial.isHomogeneous_monomial
  rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain, Finsupp.degree_eq_sum]
  have hsum : (∑ i : Fin n, e i) = e.sum (fun _ k => k) :=
    (e.sum_fintype (fun _ k => k) (fun _ => rfl)).symm
  rw [hsum]
  exact Nat.sub_add_cancel ((MvPolynomial.le_totalDegree he).trans hd)

lemma homogeneous_eval₂_scaled {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : R →+* K) (a : K) (z : Fin n → K) :
    MvPolynomial.eval₂ f (fun i => a * z i) p = a ^ d * MvPolynomial.eval₂ f z p := by
  classical
  conv_lhs => rw [MvPolynomial.eval₂_eq]
  conv_rhs => rw [MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  change f (p.coeff e) * e.prod (fun i k => (a * z i) ^ k) =
    a ^ d * (f (p.coeff e) * e.prod (fun i k => z i ^ k))
  rw [finsupp_prod_scaled]
  have hd := hp.degree_eq_sum_deg_support he
  change d = e.sum (fun _ k => k) at hd
  rw [← hd]
  ring

lemma homogeneous_root_projectiveRepresentative {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : R →+* K) (z : Fin n → K) (hz : z ≠ 0) (hroot : MvPolynomial.eval₂ f z p = 0) :
    MvPolynomial.eval₂ f (projectiveRepresentative z) p = 0 := by
  obtain ⟨a, ha, he⟩ := projectiveRepresentative_rescaling z hz
  rw [he]
  change MvPolynomial.eval₂ f (fun i => a * z i) p = 0
  rw [homogeneous_eval₂_scaled p d hp f a z, hroot, mul_zero]

end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped Pointwise
namespace APSCounting893.Main

lemma projectiveRepresentative_smul {K : Type} [Field K] {n : ℕ}
    (a : K) (ha : a ≠ 0) (v : Fin n → K) :
    projectiveRepresentative (a • v) = projectiveRepresentative v := by
  classical
  have hB : Finset.univ.filter (fun i => (a • v) i ≠ 0) = Finset.univ.filter (fun i => v i ≠ 0) := by
    ext i
    simp [ha]
  unfold projectiveRepresentative
  rw [hB]
  split_ifs with h
  · funext i
    change (a * v i) / (a * v ((Finset.univ.filter (fun j => v j ≠ 0)).min' h)) = _
    exact mul_div_mul_left _ _ ha
  · rfl

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma algebraic_laurent_integral_value_zero_of_residue_ne_zero
    {K : Type} [Field K] (D : LaurentValuationData K) (x : D.ring)
    (hx : D.residue x ≠ 0) : D.valuation x.val = 0 := by
  have hn : ¬ 0 < D.valuation x.val := fun h => hx ((D.residue_positive x).mpr h)
  exact le_antisymm (le_of_not_gt hn) x.property

lemma algebraic_laurent_projective_residue_rescaling
    {K : Type} [Field K] (D : LaurentValuationData K) {n : ℕ}
    (q r : Fin n → D.ring)
    (hq : ∃ j, D.residue (q j) ≠ 0) (hr : ∃ j, D.residue (r j) ≠ 0)
    (a : AlgebraicLaurentField K) (hscale : ∀ i, (r i).val = a * (q i).val) :
    projectiveRepresentative (fun j => D.residue (r j)) =
      projectiveRepresentative (fun j => D.residue (q j)) := by
  classical
  obtain ⟨j, hj⟩ := hq
  have hvj := algebraic_laurent_integral_value_zero_of_residue_ne_zero D (q j) hj
  have ha : 0 ≤ D.valuation a := by
    have he := D.valuation.map_mul a (q j).val
    rw [← hscale j, hvj, add_zero] at he
    rw [← he]
    exact (r j).property
  let aR : D.ring := ⟨a, ha⟩
  have hri (i : Fin n) : r i = aR * q i := Subtype.ext (hscale i)
  have hCoeff (i : Fin n) : D.residue (r i) = D.residue aR * D.residue (q i) := by
    rw [hri, map_mul]
  have ha0 : D.residue aR ≠ 0 := by
    obtain ⟨k, hk⟩ := hr
    rw [hCoeff] at hk
    exact left_ne_zero_of_mul hk
  have heq : (fun i => D.residue (r i)) = D.residue aR • (fun i => D.residue (q i)) := by
    funext i
    exact hCoeff i
  rw [heq, projectiveRepresentative_smul _ ha0]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma laurent_integral_polynomial_underlying {K : Type} [Field K]
    (D : LaurentValuationData K) {n : ℕ} (x : Fin n → D.ring)
    (f : MvPolynomial (Fin n) K) :
    (MvPolynomial.eval₂ D.coefficient x f).val =
      MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) (fun j => (x j).val) f := by
  change D.ring.subtype (MvPolynomial.eval₂ D.coefficient x f) = _
  rw [MvPolynomial.eval₂_comp_left]
  rfl

lemma laurent_integral_polynomial_residue {K : Type} [Field K]
    (D : LaurentValuationData K) {n : ℕ} (x : Fin n → D.ring)
    (f : MvPolynomial (Fin n) K) :
    D.residue (MvPolynomial.eval₂ D.coefficient x f) =
      MvPolynomial.eval (fun j => D.residue (x j)) f := by
  rw [MvPolynomial.eval₂_comp_left]
  have hC : D.residue.comp D.coefficient = RingHom.id K := RingHom.ext D.residue_coefficient
  rw [hC]
  rfl

lemma laurent_integral_inverse_of_residue_ne_zero {K : Type} [Field K]
    (D : LaurentValuationData K) (x : D.ring) (hx : D.residue x ≠ 0) :
    ∃ y : D.ring, y.val = x.val⁻¹ ∧ D.residue y = (D.residue x)⁻¹ := by
  have hxv : x.val ≠ 0 := by
    intro h
    have hx0 : x = 0 := Subtype.ext h
    exact hx (by rw [hx0, map_zero])
  have hv := algebraic_laurent_integral_value_zero_of_residue_ne_zero D x hx
  let y : D.ring := ⟨x.val⁻¹, by
    change 0 ≤ D.valuation x.val⁻¹
    rw [D.valuation.map_inv, hv, neg_zero]⟩
  have hxy : x * y = 1 := Subtype.ext (mul_inv_cancel₀ hxv)
  refine ⟨y, rfl, ?_⟩
  apply (mul_left_cancel₀ hx)
  calc
    D.residue x * D.residue y = 1 := by rw [← map_mul, hxy, map_one]
    _ = D.residue x * (D.residue x)⁻¹ := (mul_inv_cancel₀ hx).symm
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma normalized_perturbation_affine_residues_proof
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hfinite : {z : Fin n → K | ∀ i, MvPolynomial.eval z (f i) = 0}.Finite)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i,
      MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) x (f i) +
        D.parameter.val * x i ^ d i = 0})
    (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
    (hUnit : ∀ x, ∃ j, Q x j = 1)
    (hQ : ∀ x, ∃ b : AlgebraicLaurentField K, b ≠ 0 ∧
      ∀ j, (Q x j).val = b * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) :
    {z : Fin n → K | ∃ x ∈ S, D.residue (Q x 0) ≠ 0 ∧
      z = fun j => D.residue (Q x j.succ) / D.residue (Q x 0)} =
      {z : Fin n → K | ∀ i, MvPolynomial.eval z (f i) = 0} := by
  classical
  ext z
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    have hxS : ∀ i, MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) x (f i) +
        D.parameter.val * x i ^ d i = 0 := by
      change x ∈ (S : Set _) at hx
      rw [hS] at hx
      exact hx
    obtain ⟨v, hv, hvr⟩ := laurent_integral_inverse_of_residue_ne_zero D (Q x 0) hx0
    let w : Fin n → D.ring := fun j => Q x j.succ * v
    obtain ⟨b, hb, hScalar⟩ := hQ x
    have hZero : (Q x 0).val = b := by simpa only [Fin.cons_zero, mul_one] using hScalar 0
    have hwVal (j : Fin n) : (w j).val = x j := by
      change (Q x j.succ).val * v.val = x j
      rw [hv, hZero, hScalar, Fin.cons_succ]
      simpa only [mul_comm b (x j)] using mul_inv_cancel_right₀ hb (x j)
    have hwRes (j : Fin n) : D.residue (w j) =
        D.residue (Q x j.succ) / D.residue (Q x 0) := by
      change D.residue (Q x j.succ * v) = _
      rw [map_mul, hvr, div_eq_mul_inv]
    intro i
    have hRoot : MvPolynomial.eval₂ D.coefficient w (f i) + D.parameter * w i ^ d i = 0 := by
      apply Subtype.ext
      change (MvPolynomial.eval₂ D.coefficient w (f i)).val +
        D.parameter.val * (w i).val ^ d i = 0
      rw [laurent_integral_polynomial_underlying]
      have hw : (fun j => (w j).val) = x := funext hwVal
      rw [hw, hwVal]
      exact hxS i
    have hres := congrArg D.residue hRoot
    rw [map_add, map_mul, map_pow, D.residue_parameter, zero_mul, add_zero,
      laurent_integral_polynomial_residue, map_zero] at hres
    have hw : (fun j => D.residue (w j)) =
        fun j => D.residue (Q x j.succ) / D.residue (Q x 0) := funext hwRes
    rw [hw] at hres
    exact hres
  · intro hz
    obtain ⟨x, hxIntegral, hxRoot⟩ := algebraic_laurent_monomial_perturbation_lift K D n f d hfinite z hz
    have hxS : x ∈ S := by
      change x ∈ (S : Set _)
      rw [hS]
      exact hxRoot
    choose w hwVal hwRes using hxIntegral
    let r : Fin (n+1) → D.ring := Fin.cons 1 w
    have hrVal (j : Fin (n+1)) : (r j).val =
        ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j) := by
      refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · exact hwVal k
    obtain ⟨b, hb, hScalar⟩ := hQ x
    have hZero : (Q x 0).val = b := by simpa only [Fin.cons_zero, mul_one] using hScalar 0
    have hScale (j : Fin (n+1)) : Q x j = Q x 0 * r j := by
      apply Subtype.ext
      change (Q x j).val = (Q x 0).val * (r j).val
      rw [hScalar, hZero, hrVal]
    have hResZero : D.residue (Q x 0) ≠ 0 := by
      obtain ⟨j, hj⟩ := hUnit x
      have he := congrArg D.residue (hScale j)
      rw [hj, map_one, map_mul] at he
      intro h
      rw [h, zero_mul] at he
      exact one_ne_zero he
    refine ⟨x, hxS, hResZero, ?_⟩
    funext j
    rw [hScale j.succ, map_mul]
    change z j = D.residue (Q x 0) * D.residue (w j) / D.residue (Q x 0)
    rw [hwRes, mul_div_cancel_left₀ _ hResZero]
end APSCounting893.Main
end Component_7

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hfinite : {z : Fin n → K | ∀ i, MvPolynomial.eval z (f i) = 0}.Finite)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i,
      MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) x (f i) +
        D.parameter.val * x i ^ d i = 0})
    (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
    (hUnit : ∀ x, ∃ j, Q x j = 1)
    (hQ : ∀ x, ∃ b : AlgebraicLaurentField K, b ≠ 0 ∧
      ∀ j, (Q x j).val = b * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) :
    {z : Fin n → K | ∃ x ∈ S, D.residue (Q x 0) ≠ 0 ∧
      z = fun j => D.residue (Q x j.succ) / D.residue (Q x 0)} =
      {z : Fin n → K | ∀ i, MvPolynomial.eval z (f i) = 0} := by
  exact normalized_perturbation_affine_residues_proof K D n f d hfinite S hS Q hUnit hQ

