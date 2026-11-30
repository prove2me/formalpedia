-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_trace_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:51.987009+00:00
-- url     : https://prove2.me/submissions/03e09f01-585f-444e-b144-a06d7ba97ffe

import Mathlib
import Definitions.hex_49.hex_6a.Def_QEC_Coding_AlgebraicGeometry_Places_InverseAffinePlace
import Theorems.hex_50.hex_04.Thm_QEC_Coding_AlgebraicGeometry_InverseAffinePlace_rationalInvolution_X
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_3a.hex_79.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Space
import Definitions.hex_2d.hex_b1.Def_QEC_Coding_AlgebraicGeometry_Places_TwoChartGlobalPlace
import Theorems.hex_22.hex_6a.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_principalDivisor_apply
import Theorems.hex_47.hex_87.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_principalDivisor_degree_zero
import Theorems.hex_62.hex_af.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_polarDivisor_chartVariable_degree_eq_finrank
import Theorems.hex_8d.hex_8b.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_residueDegree_repackage
import Theorems.hex_b9.hex_47.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceField_finrank
open scoped Polynomial WithZero
namespace TraceInt
variable (k F : Type*) [Field k] [Finite k] [Field F]
variable [Algebra k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
variable [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
theorem mem_ringOfIntegers_of_regular (z : F)
    (hz : ∀ v : Valuation F ℤᵐ⁰, Function.Surjective v →
      v (algebraMap k[X] F Polynomial.X) ≤ 1 → v z ≤ 1) :
    IsIntegral k[X] z := by
  let O := FunctionField.ringOfIntegers k F
  have hmem : z ∈ (algebraMap O F).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    apply hz _ (v.valuation_surjective F)
    have hx : algebraMap k[X] F Polynomial.X =
        algebraMap O F (algebraMap k[X] O Polynomial.X) :=
      (IsScalarTower.algebraMap_apply k[X] O F _)
    rw [hx]
    exact v.valuation_le_one _
  obtain ⟨y, rfl⟩ := hmem
  exact y.2
theorem trace_mem_of_regular (z : F)
    (hz : ∀ v : Valuation F ℤᵐ⁰, Function.Surjective v →
      v (algebraMap k[X] F Polynomial.X) ≤ 1 → v z ≤ 1) :
    ∃ p : k[X], Algebra.trace (RatFunc k) F z = algebraMap k[X] (RatFunc k) p := by
  have hi := mem_ringOfIntegers_of_regular k F z hz
  have ht := Algebra.isIntegral_trace (R := k[X]) (L := RatFunc k) hi
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  exact ⟨p, hp.symm⟩
end TraceInt
open scoped Polynomial WithZero
open QEC.Coding.AlgebraicGeometry
namespace TraceInt
variable (k F : Type*) [Field k] [Finite k] [Field F]
variable [π : Algebra k[X] F] [ρ : Algebra (RatFunc k) F] [τ : IsScalarTower k[X] (RatFunc k) F]
variable [φ : FunctionField k F] [σ : Algebra.IsSeparable (RatFunc k) F]
theorem natDegree_le_of_reflect (p q : k[X]) (N : ℕ)
    (h : (RatFunc.X : RatFunc k)⁻¹ ^ N * algebraMap k[X] (RatFunc k) p =
      Polynomial.eval₂ (algebraMap k (RatFunc k)) (RatFunc.X : RatFunc k)⁻¹ q) :
    p.natDegree ≤ N := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  set d := q.natDegree
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible ((RatFunc.X : RatFunc k)⁻¹) := invertibleOfNonzero (inv_ne_zero hX)
  have hr := Polynomial.eval₂_reflect_mul_pow (algebraMap k (RatFunc k)) ((RatFunc.X : RatFunc k)⁻¹) d q le_rfl
  have hinv : ⅟((RatFunc.X : RatFunc k)⁻¹) = RatFunc.X := by
    rw [invOf_eq_inv, inv_inv]
  rw [hinv] at hr
  have hrefl : Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X (Polynomial.reflect d q) =
      algebraMap k[X] (RatFunc k) (Polynomial.reflect d q) := by
    rw [← Polynomial.aeval_def, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_X_left_apply]
  rw [hrefl] at hr
  have this : algebraMap k[X] (RatFunc k) (Polynomial.reflect d q) * RatFunc.X⁻¹ ^ d =
      RatFunc.X⁻¹ ^ N * algebraMap k[X] (RatFunc k) p := by rw [hr, h]
  have key : algebraMap k[X] (RatFunc k) (p * Polynomial.X ^ d) =
      algebraMap k[X] (RatFunc k) (Polynomial.reflect d q * Polynomial.X ^ N) := by
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
    have e1 : (RatFunc.X : RatFunc k)⁻¹ ^ d * RatFunc.X ^ d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hX, one_pow]
    have e2 : (RatFunc.X : RatFunc k)⁻¹ ^ N * RatFunc.X ^ N = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hX, one_pow]
    linear_combination (-(RatFunc.X ^ N * RatFunc.X ^ d)) * this +
      (algebraMap k[X] (RatFunc k) (Polynomial.reflect d q) * RatFunc.X ^ N) * e1 -
      (algebraMap k[X] (RatFunc k) p * RatFunc.X ^ d) * e2
  have key' := IsFractionRing.injective k[X] (RatFunc k) key
  have hdeg := congrArg Polynomial.natDegree key'
  rw [Polynomial.natDegree_mul hp (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow] at hdeg
  have hle : (Polynomial.reflect d q * Polynomial.X ^ N).natDegree ≤ d + N := by
    calc _ ≤ (Polynomial.reflect d q).natDegree + (Polynomial.X ^ N : k[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ d + N := by
          gcongr
          · exact Polynomial.natDegree_reflect_le.trans (by simp [d])
          · simp
  omega
theorem inv_chart_trace (w : F)
    (hreg : ∀ v : Valuation F ℤᵐ⁰, Function.Surjective v →
      v ((algebraMap (RatFunc k) F RatFunc.X)⁻¹) ≤ 1 → v w ≤ 1) :
    ∃ q : k[X], Algebra.trace (RatFunc k) F w =
      Polynomial.eval₂ (algebraMap k (RatFunc k)) (RatFunc.X : RatFunc k)⁻¹ q := by
  have hX' : @algebraMap k[X] F _ _ (@InverseAffinePlace.transportedPolynomialAlgebra k _ F _ ρ)
      Polynomial.X = (algebraMap (RatFunc k) F RatFunc.X)⁻¹ := by
    change algebraMap (RatFunc k) F (InverseAffinePlace.rationalInvolution k
      (algebraMap k[X] (RatFunc k) Polynomial.X)) = _
    rw [RatFunc.algebraMap_X, InverseAffinePlace.rationalInvolution_X, map_inv₀]
  obtain ⟨q, hq⟩ := @trace_mem_of_regular k F _ _ _
    (@InverseAffinePlace.transportedPolynomialAlgebra k _ F _ ρ)
    (@InverseAffinePlace.transportedRationalAlgebra k _ F _ ρ)
    (@InverseAffinePlace.transportedScalarTower k _ F _ ρ)
    (@InverseAffinePlace.transportedFunctionField k _ F _ ρ φ)
    (@InverseAffinePlace.transportedIsSeparable k _ F _ ρ σ) w
    (fun v hv hle => hreg v hv (hX' ▸ hle))
  have htr := @Algebra.trace_eq_of_ringEquiv (RatFunc k) (RatFunc k) F _ _ _
    (@InverseAffinePlace.transportedRationalAlgebra k _ F _ ρ) ρ
    (InverseAffinePlace.rationalInvolution k).toRingEquiv rfl w
  refine ⟨q, ?_⟩
  rw [← htr, hq]
  change InverseAffinePlace.rationalInvolution k (algebraMap k[X] (RatFunc k) q) = _
  have : algebraMap k[X] (RatFunc k) q = Polynomial.aeval (RatFunc.X : RatFunc k) q := by
    rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [this, ← Polynomial.aeval_algHom_apply]
  rw [InverseAffinePlace.rationalInvolution_X, Polynomial.aeval_def]
theorem trace_poly_natDegree_le (z : F) (N : ℕ)
    (hfin : ∀ v : Valuation F ℤᵐ⁰, Function.Surjective v →
      v (algebraMap k[X] F Polynomial.X) ≤ 1 → v z ≤ 1)
    (hinf : ∀ v : Valuation F ℤᵐ⁰, Function.Surjective v →
      1 < v (algebraMap k[X] F Polynomial.X) → v z ≤ v (algebraMap k[X] F Polynomial.X) ^ N) :
    ∃ p : k[X], p.natDegree ≤ N ∧
      Algebra.trace (RatFunc k) F z = algebraMap k[X] (RatFunc k) p := by
  obtain ⟨p, hp⟩ := trace_mem_of_regular k F z hfin
  refine ⟨p, ?_, hp⟩
  have hx' : algebraMap k[X] F Polynomial.X = algebraMap (RatFunc k) F RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]
  rw [hx'] at hfin hinf
  set x : F := algebraMap (RatFunc k) F RatFunc.X with hxdef
  have hx0 : x ≠ 0 := (map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨q, hq⟩ := inv_chart_trace k F (z * x⁻¹ ^ N) (by
    intro v hv hle
    have hvx0 : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx0
    rw [map_mul, map_pow, map_inv₀]
    rw [map_inv₀] at hle
    by_cases h1 : v x ≤ 1
    · have hz := hfin v hv h1
      have hvx : v x = 1 := by
        apply le_antisymm h1
        rwa [inv_le_one₀ (zero_lt_iff.mpr hvx0)] at hle
      rw [hvx, inv_one, one_pow, mul_one]; exact hz
    · push Not at h1
      have hz := hinf v hv h1
      calc v z * (v x)⁻¹ ^ N ≤ v x ^ N * (v x)⁻¹ ^ N := by gcongr
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hvx0, one_pow])
  apply natDegree_le_of_reflect k p q N
  rw [← hq, ← hp]
  have : z * x⁻¹ ^ N = algebraMap (RatFunc k) F ((RatFunc.X : RatFunc k)⁻¹ ^ N) * z := by
    rw [map_pow, map_inv₀, ← hxdef, mul_comm]
  rw [this, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
end TraceInt
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host.AG
open scoped WithZero
namespace TraceOrd
variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
theorem val_eq (P : GlobalPlace k F) {a : F} (ha : a ≠ 0) :
    P.valuation a = WithZero.exp (-(P.order a)) := by
  unfold GlobalPlace.order
  rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr ha)]
theorem order_mul (P : GlobalPlace k F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.order (a * b) = P.order a + P.order b := by
  unfold GlobalPlace.order
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr ha) ((Valuation.ne_zero_iff _).mpr hb)]
  ring
theorem order_pow (P : GlobalPlace k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.order (a ^ n) = n * P.order a := by
  induction n with
  | zero => simp [GlobalPlace.order]
  | succ n ih => rw [pow_succ, order_mul P (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem order_inv (P : GlobalPlace k F) {a : F} (ha : a ≠ 0) :
    P.order a⁻¹ = - P.order a := by
  have := order_mul P (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at this
  have h1 : P.order (1 : F) = 0 := by simp [GlobalPlace.order]
  linarith
theorem order_div (P : GlobalPlace k F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.order (a / b) = P.order a - P.order b := by
  rw [div_eq_mul_inv, order_mul P ha (inv_ne_zero hb), order_inv P hb]; ring
theorem order_one (P : GlobalPlace k F) : P.order (1 : F) = 0 := by simp [GlobalPlace.order]
theorem le_order_iff (P : GlobalPlace k F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    n ≤ P.order a ↔ P.valuation a ≤ WithZero.exp (-n) := by
  rw [val_eq P ha, WithZero.exp_le_exp]; omega
theorem order_add_ge (P : GlobalPlace k F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (n : ℤ) (h1 : n ≤ P.order a) (h2 : n ≤ P.order b) : n ≤ P.order (a + b) := by
  rw [le_order_iff P hab]
  rw [le_order_iff P ha] at h1; rw [le_order_iff P hb] at h2
  exact (P.valuation.map_add a b).trans (max_le h1 h2)
theorem order_add_of_lt (P : GlobalPlace k F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : P.order a < P.order b) : P.order (a + b) = P.order a := by
  have hv : P.valuation b < P.valuation a := by
    rw [val_eq P ha, val_eq P hb, WithZero.exp_lt_exp]; omega
  unfold GlobalPlace.order
  rw [Valuation.map_add_eq_of_lt_left _ hv]
theorem regular_iff (P : GlobalPlace k F) {a : F} (ha : a ≠ 0) :
    P.valuation a ≤ 1 ↔ 0 ≤ P.order a := by
  rw [le_order_iff P ha, neg_zero, WithZero.exp_zero]
end TraceOrd
open TraceOrd
namespace TraceAG
noncomputable section
variable (h : ℕ)
abbrev K := SourceField h
abbrev PL := GlobalPlace F256 (SourceField h)
open Classical in
def ordD (g : SourceField h) : Divisor (PL h) :=
  if hg : g = 0 then 0 else GlobalPlace.principalDivisor (k := F256) (F := SourceField h) (Units.mk0 g hg)
theorem ordD_apply (g : SourceField h) (hg : g ≠ 0) (P : PL h) : ordD h g P = P.order g := by
  unfold ordD; rw [dif_neg hg, GlobalPlace.principalDivisor_apply]; rfl
def pol (g : SourceField h) : Divisor (PL h) := (-ordD h g) ⊔ 0
theorem pol_apply (g : SourceField h) (hg : g ≠ 0) (P : PL h) : pol h g P = max (-(P.order g)) 0 := by
  unfold pol; rw [Finsupp.sup_apply, Finsupp.neg_apply, ordD_apply h g hg]; rfl
abbrev deg (D : Divisor (PL h)) : ℤ := Divisor.degree GlobalPlace.residueDegree D
theorem deg_add (D E : Divisor (PL h)) : deg h (D + E) = deg h D + deg h E :=
  (Divisor.degreeHom _).map_add D E
theorem deg_sub (D E : Divisor (PL h)) : deg h (D - E) = deg h D - deg h E :=
  (Divisor.degreeHom _).map_sub D E
theorem deg_smul (n : ℤ) (D : Divisor (PL h)) : deg h (n • D) = n * deg h D :=
  by rw [show deg h (n • D) = Divisor.degreeHom _ (n • D) from rfl, map_zsmul]; rfl
theorem deg_eq_sum (D : Divisor (PL h)) :
    deg h D = ∑ P ∈ D.support, D P * (GlobalPlace.residueDegree P : ℤ) := rfl
theorem deg_nonneg (D : Divisor (PL h)) (hD : ∀ P, 0 ≤ D P) : 0 ≤ deg h D := by
  rw [deg_eq_sum]
  exact Finset.sum_nonneg fun P _ => mul_nonneg (hD P) (Int.natCast_nonneg _)
theorem deg_mono (D E : Divisor (PL h)) (hDE : ∀ P, D P ≤ E P) : deg h D ≤ deg h E := by
  have := deg_nonneg h (E - D) (fun P => by rw [Finsupp.sub_apply]; linarith [hDE P])
  rw [deg_sub] at this; linarith
abbrev x0 : SourceField h := sourceCoordinates h 0
abbrev κc : Algebra F256 (SourceField h) := @AffinePlace.constantAlgebra F256 (SourceField h) _ _ (agPolyAlgebra h)
abbrev PLc := @GlobalPlace F256 (SourceField h) _ _ _ (κc h)
abbrev eR : PLc h ≃ PL h := GlobalPlace.repackageEquiv (κc h) (sourceFieldConstantAlgebra h)
theorem deg_transport (D : Divisor (PLc h)) :
    deg h (Finsupp.equivMapDomain (eR h) D) =
      Divisor.degree (GlobalPlace.residueDegree (κ := κc h)) D := by
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  change (Finsupp.mapDomain (eR h) D).sum (fun P c => c * (GlobalPlace.residueDegree P : ℤ)) =
    D.sum (fun P c => c * (GlobalPlace.residueDegree (κ := κc h) P : ℤ))
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  apply Finsupp.sum_congr
  intro P _
  congr 2
  exact GlobalPlace.residueDegree_repackage (κc h) (sourceFieldConstantAlgebra h) P
theorem x0_ne_zero : x0 h ≠ 0 := by
  intro h0
  apply sourceCoordinates_transcendental h 0
  rw [show sourceCoordinates h 0 = 0 from h0]; exact isAlgebraic_zero
theorem deg_pol_x0 : deg h (pol h (x0 h)) = 16 ^ h := by
  have H := GlobalPlace.polarDivisor_chartVariable_degree_eq_finrank F256 (SourceField h)
  rw [sourceField_finrank] at H
  have hcv : GlobalPlace.chartVariable F256 (SourceField h) = x0 h := (sourceCoordinates_zero h).symm
  rw [hcv] at H
  have heq : pol h (x0 h) = Finsupp.equivMapDomain (eR h)
      (GlobalPlace.polarDivisor F256 (SourceField h) (x0 h)) := by
    ext P
    rw [Finsupp.equivMapDomain_apply, pol_apply h _ (x0_ne_zero h)]
    unfold GlobalPlace.polarDivisor
    rw [dif_neg (x0_ne_zero h), Finsupp.sup_apply, Finsupp.neg_apply,
      GlobalPlace.principalDivisor_apply (κ := riemannRochPolarFamilyAlgebra F256 (SourceField h))]
    rfl
  rw [heq, deg_transport]
  exact_mod_cast H
abbrev xc (r : ℕ) : SourceField h := sourceCoordinates h r
theorem trans_poly_ne_zero {x : SourceField h} (hx : Transcendental F256 x) (p : Polynomial F256)
    (hp : p ≠ 0) : Polynomial.aeval x p ≠ 0 := fun h0 => hx ⟨p, hp, h0⟩
theorem xc_ne_zero (r : ℕ) : xc h r ≠ 0 := by
  have := trans_poly_ne_zero h (sourceCoordinates_transcendental h r) Polynomial.X Polynomial.X_ne_zero
  simpa using this
theorem xc_p15_ne_zero (r : ℕ) : xc h r ^ 15 + 1 ≠ 0 := by
  have := trans_poly_ne_zero h (sourceCoordinates_transcendental h r) (Polynomial.X ^ 15 + 1)
    (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
  simpa using this
theorem xc_t_ne_zero (r : ℕ) : xc h r ^ 16 + xc h r ≠ 0 := by
  have := trans_poly_ne_zero h (sourceCoordinates_transcendental h r) (Polynomial.X ^ 16 + Polynomial.X)
    (by intro h0; have := congrArg (fun p => Polynomial.coeff p 1) h0; simp at this)
  simpa using this
section local_lemmas
variable {h}
variable (P : PL h) {x y : SourceField h} (hx : x ≠ 0) (hy : y ≠ 0) (hx15 : x ^ 15 + 1 ≠ 0)
  (hrec : y ^ 16 + y = x ^ 16 / (x ^ 15 + 1))
include hx hx15
theorem c_eq_of_neg (ha : P.order x < 0) : P.order (x ^ 15 + 1) = 15 * P.order x := by
  rw [order_add_of_lt P (pow_ne_zero _ hx) one_ne_zero, order_pow P hx]
  · push_cast; ring
  · rw [order_pow P hx, order_one]; push_cast; linarith
theorem c_nonneg_of_nonneg (ha : 0 ≤ P.order x) : 0 ≤ P.order (x ^ 15 + 1) := by
  apply order_add_ge P (pow_ne_zero _ hx) one_ne_zero hx15
  · rw [order_pow P hx]; positivity
  · rw [order_one]
theorem c_eq_zero_of_pos (ha : 0 < P.order x) : P.order (x ^ 15 + 1) = 0 := by
  rw [add_comm, order_add_of_lt P one_ne_zero (pow_ne_zero _ hx), order_one]
  rw [order_pow P hx, order_one]; push_cast; positivity
theorem ordR : P.order (x ^ 16 / (x ^ 15 + 1)) = 16 * P.order x - P.order (x ^ 15 + 1) := by
  rw [order_div P (pow_ne_zero _ hx) hx15, order_pow P hx]; push_cast; ring
omit hx hx15 in
theorem ord_t_of_neg (hy : y ≠ 0) (hb : P.order y < 0) : P.order (y ^ 16 + y) = 16 * P.order y := by
  rw [order_add_of_lt P (pow_ne_zero _ hy) hy, order_pow P hy]
  · push_cast; ring
  · rw [order_pow P hy]; push_cast; linarith
include hy hrec
theorem L1 : 16 * max (-(P.order y)) 0 ≤ max (-(P.order x)) 0 + max (P.order (x ^ 15 + 1)) 0 := by
  rcases lt_or_ge (P.order y) 0 with hb | hb
  · have e1 := ord_t_of_neg P hy hb
    rw [hrec, ordR P hx hx15] at e1
    rcases lt_or_ge (P.order x) 0 with ha | ha
    · have := c_eq_of_neg P hx hx15 ha
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have : max (P.order (x ^ 15 + 1)) 0 ≥ 0 := le_max_right _ _
      omega
    · have := c_nonneg_of_nonneg P hx hx15 ha
      rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left this]
      omega
  · rw [max_eq_right (by linarith)]
    have := le_max_right (-(P.order x)) 0
    have := le_max_right (P.order (x ^ 15 + 1)) 0
    omega
omit hy hrec in
theorem L2 : max (-(P.order (x ^ 15 + 1))) 0 ≤ 15 * max (-(P.order x)) 0 := by
  rcases lt_or_ge (P.order x) 0 with ha | ha
  · rw [c_eq_of_neg P hx hx15 ha, max_eq_left (by linarith), max_eq_left (by linarith)]; ring_nf; rfl
  · have := c_nonneg_of_nonneg P hx hx15 ha
    rw [max_eq_right (by linarith)]
    positivity
end local_lemmas
def zer (g : SourceField h) : Divisor (PL h) := ordD h g ⊔ 0
theorem zer_apply (g : SourceField h) (hg : g ≠ 0) (P : PL h) : zer h g P = max (P.order g) 0 := by
  unfold zer; rw [Finsupp.sup_apply, ordD_apply h g hg]; rfl
theorem deg_zer (g : SourceField h) (hg : g ≠ 0) : deg h (zer h g) = deg h (pol h g) := by
  have h0 : deg h (ordD h g) = 0 := by
    unfold ordD; rw [dif_neg hg]
    exact GlobalPlace.principalDivisor_degree_zero F256 (SourceField h) _
  have he : ordD h g = zer h g - pol h g := by
    ext P; rw [Finsupp.sub_apply, zer_apply h g hg, pol_apply h g hg, ordD_apply h g hg]
    rcases le_total 0 (P.order g) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  rw [he, deg_sub] at h0; linarith
theorem pol_nonneg (g : SourceField h) (P : PL h) : 0 ≤ pol h g P := by
  unfold pol; rw [Finsupp.sup_apply]; exact le_max_right _ _
theorem zer_nonneg (g : SourceField h) (P : PL h) : 0 ≤ zer h g P := by
  unfold zer; rw [Finsupp.sup_apply]; exact le_max_right _ _
theorem deg_pol_succ_le (r : ℕ) (hr : r < h) :
    deg h (pol h (xc h (r + 1))) ≤ deg h (pol h (xc h r)) := by
  have hx := xc_ne_zero h r
  have hy := xc_ne_zero h (r + 1)
  have hx15 := xc_p15_ne_zero h r
  have hrec : xc h (r + 1) ^ 16 + xc h (r + 1) = xc h r ^ 16 / (xc h r ^ 15 + 1) :=
    sourceCoordinates_recursion h r hr
  have h1 : deg h ((16 : ℤ) • pol h (xc h (r + 1))) ≤
      deg h (pol h (xc h r) + zer h (xc h r ^ 15 + 1)) := by
    apply deg_mono
    intro P
    rw [Finsupp.smul_apply, Finsupp.add_apply, pol_apply h _ hy, pol_apply h _ hx,
      zer_apply h _ hx15, smul_eq_mul]
    exact L1 P hx hy hx15 hrec
  have h2 : deg h (pol h (xc h r ^ 15 + 1)) ≤ deg h ((15 : ℤ) • pol h (xc h r)) := by
    apply deg_mono
    intro P
    rw [Finsupp.smul_apply, pol_apply h _ hx, pol_apply h _ hx15, smul_eq_mul]
    exact L2 P hx hx15
  rw [deg_smul, deg_add, deg_zer h _ hx15] at h1
  rw [deg_smul] at h2
  linarith
theorem deg_pol_xc_le (r : ℕ) (hr : r ≤ h) : deg h (pol h (xc h r)) ≤ 16 ^ h := by
  induction r with
  | zero => exact (deg_pol_x0 h).le
  | succ r ih => exact (deg_pol_succ_le h r (by omega)).trans (ih (by omega))
abbrev tt : SourceField h := x0 h ^ 16 + x0 h
theorem pol_tt (P : PL h) : pol h (tt h) P = 16 * pol h (x0 h) P := by
  have hx := x0_ne_zero h
  have ht : tt h ≠ 0 := xc_t_ne_zero h 0
  rw [pol_apply h _ ht, pol_apply h _ hx]
  rcases lt_or_ge (P.order (x0 h)) 0 with ha | ha
  · rw [ord_t_of_neg P hx ha, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · have : 0 ≤ P.order (tt h) := by
      apply order_add_ge P (pow_ne_zero _ hx) hx ht
      · rw [order_pow P hx]; positivity
      · exact ha
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
theorem deg_zer_tt : deg h (zer h (tt h)) = 16 * 16 ^ h := by
  rw [deg_zer h _ (xc_t_ne_zero h 0)]
  have : pol h (tt h) = (16 : ℤ) • pol h (x0 h) := by
    ext P; rw [Finsupp.smul_apply, pol_tt, smul_eq_mul]
  rw [this, deg_smul, deg_pol_x0]
theorem support_regular (P : PL h) (h1 : pol h (x0 h) P = 0) (h2 : zer h (tt h) P = 0) :
    ∀ r ≤ h, 0 ≤ P.order (xc h r) ∧ P.order (xc h r ^ 16 + xc h r) = 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    have hx := x0_ne_zero h
    rw [pol_apply h _ hx] at h1
    rw [zer_apply h _ (xc_t_ne_zero h 0)] at h2
    have ha : 0 ≤ P.order (x0 h) := by
      have := le_max_left (-(P.order (x0 h))) 0; omega
    refine ⟨ha, ?_⟩
    have : 0 ≤ P.order (tt h) := by
      apply order_add_ge P (pow_ne_zero _ hx) hx (xc_t_ne_zero h 0)
      · rw [order_pow P hx]; positivity
      · exact ha
    have := le_max_left (P.order (tt h)) 0
    exact le_antisymm (by omega) (by assumption)
  | succ r ih =>
    intro hr
    obtain ⟨ha, ht⟩ := ih (by omega)
    have hx := xc_ne_zero h r
    have hy := xc_ne_zero h (r + 1)
    have hx15 := xc_p15_ne_zero h r
    have hrec : xc h (r + 1) ^ 16 + xc h (r + 1) = xc h r ^ 16 / (xc h r ^ 15 + 1) :=
      sourceCoordinates_recursion h r (by omega)
    have hc := c_nonneg_of_nonneg P hx hx15 ha
    have hfac : xc h r ^ 16 + xc h r = xc h r * (xc h r ^ 15 + 1) := by ring
    rw [hfac, order_mul P hx hx15] at ht
    have ha0 : P.order (xc h r) = 0 := by omega
    have hc0 : P.order (xc h r ^ 15 + 1) = 0 := by omega
    have hR : P.order (xc h (r + 1) ^ 16 + xc h (r + 1)) = 0 := by
      rw [hrec, ordR P hx hx15, ha0, hc0]; ring
    refine ⟨?_, hR⟩
    by_contra hneg
    push Not at hneg
    have := ord_t_of_neg P hy hneg
    omega
abbrev Qz : ℤ := (Qst h : ℤ)
theorem Qz_pos : 0 < Qz h := by unfold Qz Qst; positivity
theorem fifteen_h_le : (15 * h : ℤ) ≤ Qz h := by
  have hm : h / 4 < 16 ^ (h / 4) := Nat.lt_pow_self (by norm_num)
  have h4 : h ≤ 4 * (h / 4) + 3 := by omega
  have : 15 * h ≤ Qst h := by
    unfold Qst kap
    rw [pow_add]
    norm_num
    nlinarith
  exact_mod_cast this
def B0 : Divisor (PL h) := ∑ r ∈ Finset.range h, (15 : ℤ) • pol h (xc h (r + 1))
theorem B0_apply (P : PL h) : B0 h P = ∑ r ∈ Finset.range h, 15 * pol h (xc h (r + 1)) P := by
  unfold B0; rw [Finsupp.finsetSum_apply]; rfl
theorem B0_nonneg (P : PL h) : 0 ≤ B0 h P := by
  rw [B0_apply]; exact Finset.sum_nonneg fun r _ => mul_nonneg (by norm_num) (pol_nonneg h _ P)
def cdiv (n : ℤ) : ℤ := (n + (Qz h - 1)) / Qz h
theorem cdiv_zero : cdiv h 0 = 0 := by
  unfold cdiv; rw [zero_add]; exact Int.ediv_eq_zero_of_lt (by linarith [Qz_pos h]) (by linarith)
theorem cdiv_ge (n : ℤ) : n ≤ Qz h * cdiv h n := by
  have := Int.lt_ediv_add_one_mul_self (n + (Qz h - 1)) (Qz_pos h)
  unfold cdiv; nlinarith
theorem cdiv_le (n : ℤ) : Qz h * cdiv h n ≤ n + (Qz h - 1) := by
  have := Int.ediv_mul_le (n + (Qz h - 1)) (Qz_pos h).ne'
  unfold cdiv; linarith
theorem cdiv_nonneg (n : ℤ) (hn : 0 ≤ n) : 0 ≤ cdiv h n := by
  unfold cdiv; exact Int.ediv_nonneg (by linarith [Qz_pos h]) (Qz_pos h).le
def Bc : Divisor (PL h) := Finsupp.mapRange (cdiv h) (cdiv_zero h) (B0 h)
theorem Bc_apply (P : PL h) : Bc h P = cdiv h (B0 h P) := by unfold Bc; rw [Finsupp.mapRange_apply]
def GG : Divisor (PL h) := (119 : ℤ) • pol h (x0 h) - Bc h
theorem GG_apply (P : PL h) : GG h P = 119 * pol h (x0 h) P - Bc h P := by
  unfold GG; rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
def EE : Divisor (PL h) := pol h (x0 h) + zer h (tt h)
theorem pol_eq_zero_of_order (g : SourceField h) (hg : g ≠ 0) (P : PL h) (ho : 0 ≤ P.order g) :
    pol h g P = 0 := by
  rw [pol_apply h g hg]; exact max_eq_right (by linarith)
theorem B0_eq_zero (P : PL h) (h1 : pol h (x0 h) P = 0) (h2 : zer h (tt h) P = 0) : B0 h P = 0 := by
  rw [B0_apply]
  apply Finset.sum_eq_zero
  intro r hr
  have := (support_regular h P h1 h2 (r + 1) (by simp at hr; omega)).1
  rw [pol_eq_zero_of_order h _ (xc_ne_zero h _) P this, mul_zero]
theorem Bc_bound (P : PL h) : Qz h * Bc h P ≤ B0 h P + Qz h * EE h P := by
  rw [Bc_apply]
  have hE : 0 ≤ EE h P := by
    unfold EE; rw [Finsupp.add_apply]; linarith [pol_nonneg h (x0 h) P, zer_nonneg h (tt h) P]
  by_cases hz : pol h (x0 h) P = 0 ∧ zer h (tt h) P = 0
  · rw [B0_eq_zero h P hz.1 hz.2, cdiv_zero]; nlinarith [Qz_pos h]
  · have hE1 : 1 ≤ EE h P := by
      unfold EE; rw [Finsupp.add_apply]
      have := pol_nonneg h (x0 h) P; have := zer_nonneg h (tt h) P
      by_contra hc; push Not at hc
      exact hz ⟨by omega, by omega⟩
    have := cdiv_le h (B0 h P)
    nlinarith [Qz_pos h]
theorem deg_B0_le : deg h (B0 h) ≤ 15 * h * 16 ^ h := by
  unfold B0
  rw [show deg h (∑ r ∈ Finset.range h, (15 : ℤ) • pol h (xc h (r + 1))) =
      ∑ r ∈ Finset.range h, deg h ((15 : ℤ) • pol h (xc h (r + 1))) from
      map_sum (Divisor.degreeHom _) _ _]
  calc ∑ r ∈ Finset.range h, deg h ((15 : ℤ) • pol h (xc h (r + 1)))
      ≤ ∑ r ∈ Finset.range h, (15 * 16 ^ h : ℤ) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [deg_smul]
        have := deg_pol_xc_le h (r + 1) (by simp at hr; omega)
        linarith
    _ = 15 * h * 16 ^ h := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
theorem deg_EE : deg h (EE h) = 17 * 16 ^ h := by
  unfold EE; rw [deg_add, deg_pol_x0, deg_zer_tt]; ring
theorem Bc_nonneg (P : PL h) : 0 ≤ Bc h P := by rw [Bc_apply]; exact cdiv_nonneg h _ (B0_nonneg h P)
theorem deg_Bc_le : deg h (Bc h) ≤ 18 * 16 ^ h := by
  have h1 : deg h (Qz h • Bc h) ≤ deg h (B0 h + Qz h • EE h) := by
    apply deg_mono; intro P
    rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact Bc_bound h P
  rw [deg_smul, deg_add, deg_smul, deg_EE] at h1
  have h2 := deg_B0_le h
  have h3 := fifteen_h_le h
  have h4 : (0 : ℤ) ≤ 16 ^ h := by positivity
  have h5 : deg h (B0 h) ≤ Qz h * 16 ^ h := by nlinarith
  have h6 : Qz h * deg h (Bc h) ≤ Qz h * (18 * 16 ^ h) := by nlinarith
  exact le_of_mul_le_mul_left h6 (Qz_pos h)
theorem deg_GG : deg h (GG h) = 119 * 16 ^ h - deg h (Bc h) := by
  unfold GG; rw [deg_sub, deg_smul, deg_pol_x0]
theorem exp_sum (s : Finset ℕ) (g : ℕ → ℤ) :
    WithZero.exp (∑ i ∈ s, g i) = ∏ i ∈ s, WithZero.exp (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, WithZero.exp_add, ih]
theorem val_le_exp_pol (P : PL h) (g : SourceField h) (hg : g ≠ 0) :
    P.valuation g ≤ WithZero.exp (pol h g P) := by
  rw [val_eq P hg, pol_apply h g hg, WithZero.exp_le_exp]; exact le_max_left _ _
theorem mono_bound (P : PL h) (a : Fin h → Fin 16) :
    P.valuation (agMono h a) ≤ WithZero.exp (B0 h P) := by
  rw [B0_apply, exp_sum, ← Fin.prod_univ_eq_prod_range (fun r => WithZero.exp (15 * pol h (xc h (r + 1)) P)) h]
  unfold agMono
  rw [map_prod]
  apply Finset.prod_le_prod'
  intro r _
  rw [map_pow]
  have hx := xc_ne_zero h ((r : ℕ) + 1)
  have h1 := val_le_exp_pol h P _ hx
  have hp := pol_nonneg h (xc h ((r : ℕ) + 1)) P
  calc P.valuation (sourceCoordinates h ((r : ℕ) + 1)) ^ (a r : ℕ)
      ≤ WithZero.exp (pol h (xc h ((r : ℕ) + 1)) P) ^ (a r : ℕ) := pow_le_pow_left' h1 _
    _ = WithZero.exp ((a r : ℕ) * pol h (xc h ((r : ℕ) + 1)) P) := by
        rw [← WithZero.exp_nsmul, nsmul_eq_mul]
    _ ≤ WithZero.exp (15 * pol h (xc h ((r : ℕ) + 1)) P) := by
        rw [WithZero.exp_le_exp]
        have : ((a r : ℕ) : ℤ) ≤ 15 := by have := (a r).2; omega
        nlinarith
theorem z_bound (P : PL h) (f : SourceField h) (hf : P.valuation f ≤ WithZero.exp (GG h P))
    (a : Fin h → Fin 16) (j : ℕ) :
    P.valuation (x0 h ^ j * agMono h a * f ^ Qst h) ≤
      P.valuation (x0 h) ^ j * WithZero.exp (119 * Qz h * pol h (x0 h) P) := by
  rw [map_mul, map_mul, map_pow, map_pow, mul_assoc]
  apply mul_le_mul' le_rfl
  calc P.valuation (agMono h a) * P.valuation f ^ Qst h
      ≤ WithZero.exp (B0 h P) * WithZero.exp (GG h P) ^ Qst h :=
        mul_le_mul' (mono_bound h P a) (pow_le_pow_left' hf _)
    _ = WithZero.exp (B0 h P + Qz h * GG h P) := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]
    _ ≤ WithZero.exp (119 * Qz h * pol h (x0 h) P) := by
        rw [WithZero.exp_le_exp, GG_apply, Bc_apply]
        have := cdiv_ge h (B0 h P)
        nlinarith
theorem algebraMap_X : algebraMap (Polynomial F256) (SourceField h) Polynomial.X = x0 h := by
  change algebraMap (RatFunc F256) (SourceField h) (algebraMap (Polynomial F256) (RatFunc F256) Polynomial.X) = _
  rw [RatFunc.algebraMap_X]; exact (sourceCoordinates_zero h).symm
theorem main (Q : Pt h → RationalPlace F256 (SourceField h))
    (hQ : ∀ P, IsAgPlace h P (Q P)) :
    ∃ (G : Divisor (GlobalPlace F256 (SourceField h))) (_ : ∀ P, G (Q P).place = 0),
      (80 * 16 ^ h : ℤ) ≤ Divisor.degree GlobalPlace.residueDegree G ∧
      Divisor.degree GlobalPlace.residueDegree G ≤ 119 * 16 ^ h ∧
      ∀ f ∈ GlobalPlace.riemannRochSubmodule G, ∀ (a : Fin h → Fin 16) (j : ℕ), j < Qst h →
        ∃ p : Polynomial F256, p.natDegree < 120 * Qst h ∧
          Algebra.trace (RatFunc F256) (SourceField h)
              (sourceCoordinates h 0 ^ j * agMono h a * f ^ Qst h) =
            algebraMap (Polynomial F256) (RatFunc F256) p := by
  refine ⟨GG h, ?_, ?_, ?_, ?_⟩
  · intro P
    have hreg : ∀ i : Fin (h + 1), 0 ≤ (Q P).place.order (sourceCoordinates h i) := by
      intro i
      obtain ⟨hr, _⟩ := hQ P i
      exact (regular_iff _ (xc_ne_zero h i)).mp hr
    have h1 : pol h (x0 h) (Q P).place = 0 :=
      pol_eq_zero_of_order h _ (x0_ne_zero h) _ (hreg 0)
    have h2 : B0 h (Q P).place = 0 := by
      rw [B0_apply]
      apply Finset.sum_eq_zero
      intro r hr
      have := hreg ⟨r + 1, by simp at hr; omega⟩
      rw [pol_eq_zero_of_order h _ (xc_ne_zero h _) _ this, mul_zero]
    rw [GG_apply, h1, Bc_apply, h2, cdiv_zero]; ring
  · have := deg_Bc_le h
    have hp : (0:ℤ) ≤ 16 ^ h := by positivity
    change (80 * 16 ^ h : ℤ) ≤ deg h (GG h)
    rw [deg_GG]; linarith
  · have := deg_nonneg h (Bc h) (Bc_nonneg h)
    change deg h (GG h) ≤ 119 * 16 ^ h
    rw [deg_GG]; linarith
  · intro f hf a j hj
    obtain ⟨p, hp, htr⟩ := TraceInt.trace_poly_natDegree_le F256 (SourceField h)
      (sourceCoordinates h 0 ^ j * agMono h a * f ^ Qst h) (119 * Qst h + j)
      (by
        intro v hv hle
        rw [algebraMap_X] at hle
        let P : PL h := ⟨v, hv⟩
        have hb := z_bound h P f (hf P) a j
        have ho : 0 ≤ P.order (x0 h) := (regular_iff P (x0_ne_zero h)).mp hle
        rw [pol_eq_zero_of_order h _ (x0_ne_zero h) P ho, mul_zero, WithZero.exp_zero, mul_one] at hb
        exact hb.trans (pow_le_one₀ zero_le' hle))
      (by
        intro v hv hgt
        rw [algebraMap_X] at hgt ⊢
        let P : PL h := ⟨v, hv⟩
        have hb := z_bound h P f (hf P) a j
        have ho : P.order (x0 h) < 0 := by
          by_contra hc; push Not at hc
          exact absurd ((regular_iff P (x0_ne_zero h)).mpr hc) (not_le.mpr hgt)
        rw [pol_apply h _ (x0_ne_zero h), max_eq_left (by linarith)] at hb
        have hv0 : v (x0 h) = WithZero.exp (-(P.order (x0 h))) := val_eq P (x0_ne_zero h)
        refine hb.trans (le_of_eq ?_)
        change v (x0 h) ^ j * _ = v (x0 h) ^ (119 * Qst h + j)
        rw [hv0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul,
          nsmul_eq_mul]
        congr 1; push_cast; ring)
    exact ⟨p, by omega, htr⟩
end
end TraceAG
open MetricSelfDualCompletion.Completion.Host.AG in
theorem solution (h : ℕ) (Q : Pt h → RationalPlace F256 (SourceField h))
    (hQ : ∀ P, IsAgPlace h P (Q P)) :
    ∃ (G : Divisor (GlobalPlace F256 (SourceField h))) (_ : ∀ P, G (Q P).place = 0),
      (80 * 16 ^ h : ℤ) ≤ Divisor.degree GlobalPlace.residueDegree G ∧
      Divisor.degree GlobalPlace.residueDegree G ≤ 119 * 16 ^ h ∧
      ∀ f ∈ GlobalPlace.riemannRochSubmodule G, ∀ (a : Fin h → Fin 16) (j : ℕ), j < Qst h →
        ∃ p : Polynomial F256, p.natDegree < 120 * Qst h ∧
          Algebra.trace (RatFunc F256) (SourceField h)
              (sourceCoordinates h 0 ^ j * agMono h a * f ^ Qst h) =
            algebraMap (Polynomial F256) (RatFunc F256) p :=
  TraceAG.main h Q hQ
