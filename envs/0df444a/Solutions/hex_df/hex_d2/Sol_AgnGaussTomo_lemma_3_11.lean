-- Prove2me | solution 1 for AgnGaussTomo.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:07:20.479317+00:00
-- url     : https://prove2.me/submissions/6768ae4c-babe-41c2-b8bd-550c0d78c235

import Mathlib
import Definitions.hex_5e.hex_05.Def_AgnGaussTomo_psi
import Theorems.hex_43.hex_3e.Thm_AgnGaussTomo_lemma_3_10

open AgnGaussTomo MvPolynomial
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped NNReal ENNReal BigOperators

/-!
The polynomial embedding sends a Bargmann monomial coefficient to its Fock coefficient
by multiplying by the square root of the multi-index factorial. In these coordinates,
multiplication by the linear-plus-quadratic exponent is exactly the creation operator
`Kop`. The finite-photon estimate controls every polarized power of that exponent.
-/
namespace BargmannDerivatives
noncomputable section
private abbrev Occ (n : ℕ) := Occupation (Fin n)
private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev Fock (n : ℕ) := Hilbert (Occ n)

private def fac {n : ℕ} (u : Occ n) : ℝ := ∏ i, ((u i).factorial : ℝ)

private def coef {n : ℕ} (p : Pol n) (u : Occ n) : ℂ :=
  (Real.sqrt (fac u) : ℂ) * coeff (Finsupp.equivFunOnFinite.symm u) p

private lemma coef_mem {n : ℕ} (p : Pol n) : Memℓp (coef p) 2 := by
  classical
  apply Memℓp.of_exponent_ge (q := 0) _ (by norm_num)
  apply memℓp_zero
  apply (p.support.finite_toSet.image (fun a : Fin n →₀ ℕ => (⇑a : Occ n))).subset
  intro u hu
  refine ⟨Finsupp.equivFunOnFinite.symm u, ?_, rfl⟩
  apply MvPolynomial.mem_support_iff.mpr
  intro hc
  exact hu (by simp [coef,hc])

private def embed {n : ℕ} : Pol n →ₗ[ℝ] Fock n where
  toFun p := ⟨coef p, coef_mem p⟩
  map_add' p q := by ext u; change coef (p+q) u = coef p u + coef q u; simp [coef,mul_add]
  map_smul' r p := by
    ext u
    change coef (r • p) u = r • coef p u
    simp [coef,Complex.real_smul, mul_left_comm]

private lemma embed_apply {n : ℕ} (p : Pol n) (u : Occ n) : embed p u = coef p u := rfl

private lemma fac_lower {n : ℕ} (u : Occ n) (i : Fin n) (hu : 1 ≤ u i) :
    fac u = (u i : ℝ) * fac (Function.update u i (u i-1)) := by
  classical
  have h (j : Fin n) : ((Function.update u i (u i-1) j).factorial : ℝ) =
      Function.update (fun j => ((u j).factorial : ℝ)) i ((u i-1).factorial : ℝ) j := by
    by_cases hj : j=i <;> simp [hj]
  unfold fac
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e : (u i).factorial = u i * (u i-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hu]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hu]
  push_cast [e]
  ring

private lemma embed_X {n : ℕ} (p : Pol n) (i : Fin n) (u : Occ n) :
    embed (X i * p) u = create i (embed p) u := by
  classical
  let a := Finsupp.equivFunOnFinite.symm u
  have he : i ∈ a.support ↔ 1 ≤ u i := by
    simp only [Finsupp.mem_support_iff]
    change u i ≠ 0 ↔ _
    omega
  change (Real.sqrt (fac u) : ℂ) * coeff a (X i*p) = _
  rw [coeff_X_mul']
  by_cases hu : 1 ≤ u i
  · rw [if_pos (he.mpr hu), create, if_pos hu]
    have hidx : a - Finsupp.single i 1 =
        Finsupp.equivFunOnFinite.symm (Function.update u i (u i-1)) := by
      ext j
      by_cases e : j=i <;> simp [a,e,Function.update_of_ne]
    rw [hidx, embed_apply, coef, fac_lower u i hu, Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    ring
  · simp [hu, create, he.not.mpr hu]

private def poly {n : ℕ} (θ : Pspace n) : Pol n :=
  ∑ i, C (θ.b i) * X i + C (1/2 : ℂ) * ∑ i, ∑ j, C (θ.A i j) * X i * X j

private lemma b_add {n : ℕ} (x y : Pspace n) (i : Fin n) :
    (x+y).b i = x.b i + y.b i := by simp [Pspace.b]; ring

private lemma A_add {n : ℕ} (x y : Pspace n) (i j : Fin n) :
    (x+y).A i j = x.A i j + y.A i j := by simp [Pspace.A]; ring

private lemma b_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i : Fin n) :
    (r • x).b i = (r : ℂ) * x.b i := by simp [Pspace.b]; ring

private lemma A_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i j : Fin n) :
    (r • x).A i j = (r : ℂ) * x.A i j := by simp [Pspace.A]; ring

private def polyMap (n : ℕ) : Pspace n →ₗ[ℝ] Pol n where
  toFun := poly
  map_add' x y := by
    simp only [poly, b_add,A_add,map_add,add_mul, Finset.sum_add_distrib,mul_add]
    ring
  map_smul' r x := by
    change poly (r • x) = (r:ℝ) • poly x
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ (Pol n)]
    change poly (r • x) = C (r : ℂ) * poly x
    simp only [poly, b_smul, A_smul, map_mul, mul_assoc, ← Finset.mul_sum]
    ring

private lemma embed_Cmul {n : ℕ} (a : ℂ) (p : Pol n) (u : Occ n) :
    embed (C a * p) u = a * embed p u := by
  simp only [embed_apply, coef, coeff_C_mul]
  ring

private lemma embed_poly_mul {n : ℕ} (θ : Pspace n) (p : Pol n) :
    ⇑(embed (poly θ * p)) = Kop θ (embed p) := by
  funext u
  simp only [poly,add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, embed_Cmul, embed_X, Kop]
  have he (j : Fin n) : ⇑(embed (X j * p)) = create j (embed p) := funext (embed_X p j)
  simp_rw [he]

private def words (n k : ℕ) : MultilinearMap ℝ (fun _ : Fin k => Pspace n) (Fock n) :=
  embed.compMultilinearMap ((MultilinearMap.mkPiAlgebra ℝ (Fin k) (Pol n)).compLinearMap
    (fun _ => polyMap n))

@[simp] private lemma words_val {n k : ℕ} (h : Fin k → Pspace n) :
    words n k h = embed (∏ i, poly (h i)) := rfl

private lemma words_cons {n k : ℕ} (h : Fin (k+1) → Pspace n) :
    ⇑(words n (k+1) h) = Kop (h 0) (words n k (Fin.tail h)) := by
  rw [words_val, Fin.prod_univ_succ, embed_poly_mul, words_val]
  rfl

private lemma fock_norm_sq {n : ℕ} (f : Fock n) : ‖f‖ ^ 2 = ∑' u, ‖f u‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f

private lemma fock_norm {n : ℕ} (f : Fock n) : ‖f‖ = Real.sqrt (∑' u, ‖f u‖ ^ 2) := by
  rw [← fock_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma embed_one {n : ℕ} (u : Occ n) :
    embed (1 : Pol n) u = if u = 0 then 1 else 0 := by
  classical
  have h : (Finsupp.equivFunOnFinite.symm u = 0) ↔ u = 0 := by
    constructor
    · intro he
      funext i
      exact DFunLike.congr_fun he i
    · rintro rfl
      ext i
      rfl
  by_cases he : u=0
  · subst u
    simp [embed_apply, coef, fac, h.mpr rfl]
  · simp [embed_apply, coef, coeff_one, he, Ne.symm (h.not.mpr he)]

private lemma create_ne {n : ℕ} (f : Occ n → ℂ) (i : Fin n) (u : Occ n) (h : create i f u ≠ 0) :
    ∃ v : Occ n, f v ≠ 0 ∧ (∑ j, u j) = (∑ j, v j) + 1 := by
  by_cases hi : 1 ≤ u i
  · refine ⟨Function.update u i (u i-1), ?_, ?_⟩
    · intro he
      exact h (by simp [create, hi, he])
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
      have e := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
      omega
  · exact (h (by simp [create, hi])).elim

/-- A term of degree k in the parameters contains k to 2k photons. -/
private lemma word_band {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) (u : Occ n)
    (hu : words n k h u ≠ 0) : k ≤ ∑ j, u j ∧ ∑ j, u j ≤ 2*k := by
  classical
  induction k generalizing u with
  | zero =>
    have e : u=0 := by
      by_contra ne
      exact hu (by simp [words_val, embed_one, ne])
    simp [e]
  | succ k ih =>
    let f := words n k (Fin.tail h)
    have hrow : Kop (h 0) f u ≠ 0 := by
      rw [← words_cons] 
      exact hu
    by_cases hl : ∀ i, create i f u = 0
    · by_cases hq : ∀ i j, create i (create j f) u = 0
      · exact (hrow (by simp [Kop, hl, hq])).elim
      · push Not at hq
        obtain ⟨i,j,hij⟩ := hq
        obtain ⟨v,hv,ev⟩ := create_ne _ i u hij
        obtain ⟨w,hw,ew⟩ := create_ne _ j v hv
        have := ih (Fin.tail h) w hw
        omega
    · push Not at hl
      obtain ⟨i,hi⟩ := hl
      obtain ⟨v,hv,ev⟩ := create_ne _ i u hi
      have := ih (Fin.tail h) v hv
      omega

private lemma word_low {n k : ℕ} (h : Fin k → Pspace n) : LowPhoton (2*k) (words n k h) := by
  intro u hu
  by_contra hne
  exact (not_lt_of_ge (word_band k h u hne).2) hu

private lemma word_bound {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) :
    ‖words n k h‖ ≤ 4^k * k.factorial * ∏ i, ‖h i‖ := by
  classical
  induction k with
  | zero =>
    rw [fock_norm]
    simp [words_val, embed_one, apply_ite]
  | succ k ih =>
    have hstep := AgnGaussTomo.lemma_3_10 n (h 0) (2*k) (words n k (Fin.tail h))
      (word_low (Fin.tail h))
    rw [← words_cons, ← fock_norm, ← fock_norm] at hstep
    calc
      _ ≤ _ := hstep
      _ ≤ 2*((2*k:ℕ)+2 : ℝ)*‖h 0‖*(4^k * k.factorial * ∏ i, ‖Fin.tail h i‖) := by
        gcongr
        exact ih _
      _ = _ := by rw [Nat.factorial_succ, Fin.prod_univ_succ, pow_succ]; push_cast; dsimp [Fin.tail]; ring

/-- Multilinear Taylor coefficients of the unnormalized Fock vector. -/
noncomputable def rawSeries (n : ℕ) : FormalMultilinearSeries ℝ (Pspace n) (Fock n) :=
  fun k => ((k.factorial : ℝ)⁻¹) •
    (words n k).mkContinuous (4^k * k.factorial) (word_bound k)

theorem rawSeries_bound (n k : ℕ) : ‖rawSeries n k‖ ≤ 4^k := by
  rw [rawSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (4^k * k.factorial) := by
      gcongr
      apply MultilinearMap.mkContinuous_norm_le
      positivity
    _ = _ := by field_simp

private lemma raw_radius (n : ℕ) : (↑(1/4 : ℝ≥0) : ℝ≥0∞) ≤ (rawSeries n).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro k
  calc
    _ ≤ (4:ℝ)^k * ((1/4 : ℝ≥0):ℝ)^k := by gcongr; exact rawSeries_bound n k
    _ = _ := by rw [← mul_pow]; norm_num

private lemma inside {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    x ∈ Metric.eball (0 : Pspace n) (rawSeries n).radius := by
  apply lt_of_lt_of_le _ (raw_radius n)
  rw [edist_dist, dist_zero_right]
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
  exact_mod_cast hx

private def raw {n : ℕ} (x : Pspace n) : Fock n := (rawSeries n).sum x

private lemma raw_coords {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) (u : Occ n) :
    raw x u = Phi x u := by
  classical
  have h := (rawSeries n).hasSum (inside x hx)
  have e := (lp.evalCLM ℝ (fun _ : Occ n => ℂ) 2 u).hasSum h
  change HasSum (fun k => rawSeries n k (fun _ => x) u) (raw x u) at e
  rw [← e.tsum_eq, tsum_eq_sum (s := Finset.range (∑ i, u i + 1))]
  · unfold Phi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ((k.factorial : ℝ)⁻¹) • (embed (∏ _ : Fin k, poly x) u) = _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, embed_apply, coef,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, fac, poly]
    ring
  · intro k hk
    have hlt : (∑ i, u i) < k := by simpa [Finset.mem_range] using hk
    have hw : words n k (fun _ => x) u = 0 := by
      by_contra hne
      exact (not_lt_of_ge (word_band k _ u hne).1) hlt
    change (k.factorial : ℝ)⁻¹ • (words n k (fun _ => x) u) = 0
    rw [hw, smul_zero]

private lemma raw_ne {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : raw x ≠ 0 := by
  intro he
  have h := raw_coords x hx 0
  rw [he] at h
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  simp [Phi, h0] at h

private lemma raw_analytic {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    AnalyticAt ℝ raw x :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).analyticAt_of_mem
    (inside x hx)

private lemma psi_normalized {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    psi x = ‖raw x‖⁻¹ • raw x := by
  classical
  let v := raw x
  have hsq : (∑' u, ‖Phi x u‖^2) = ‖v‖^2 := by simp_rw [← raw_coords x hx]; exact (fock_norm_sq _).symm
  have hscale : (∑' u, ‖Phi x u‖ ^ 2) ^ (-(1/2 : ℝ)) = ‖v‖⁻¹ := by
    rw [hsq,Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have eqc : (fun u => ((‖v‖⁻¹ : ℝ) : ℂ) * Phi x u) = ⇑(‖v‖⁻¹ • v) := by
    funext u
    rw [← raw_coords x hx]
    rfl
  let w : Occ n → ℂ := fun u => (((∑' z, ‖Phi x z‖^2)^(-(1/2 : ℝ)) : ℝ) : ℂ) * Phi x u
  have hw : w = ⇑(‖v‖⁻¹ • v) := by simpa only [w, hscale] using eqc
  have hm : Memℓp w 2 := hw ▸ lp.memℓp _
  change (if h : Memℓp w 2 then ⟨w, h⟩ else 0 : Fock n) = _
  rw [dif_pos hm]
  exact Subtype.ext hw

/-- The normalized Bargmann state is smooth throughout the open ball of radius 1/4. -/
theorem smooth_psi {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) (k : ℕ) :
    ContDiffAt ℝ k psi x := by
  have he : psi (n:=n) =ᶠ[nhds x] (fun y => ‖raw y‖⁻¹ • raw y) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with y hy
    exact psi_normalized y hy
  have hr : ContDiffAt ℝ k raw x := (raw_analytic x hx).contDiffAt
  exact ((hr.norm ℂ (raw_ne x hx)).inv (norm_ne_zero_iff.mpr (raw_ne x hx)) |>.smul hr).congr_of_eventuallyEq he

/-- Moving the origin by at most 1/8 changes the coefficient bound from 4^k to 2·8^k. -/
private lemma shift_bound {n : ℕ} (x : Pspace n) (hx : ‖x‖ ≤ 1/8) (k : ℕ) :
    ‖(rawSeries n).changeOrigin x k‖ ≤ 2*8^k := by
  classical
  let p := rawSeries n
  have hc (l : ℕ) :
      ‖p.changeOriginSeries k l (fun _ => x)‖ ≤ ((l+k).choose k : ℝ)*4^k*(1/2:ℝ)^l := by
    have ht := p.nnnorm_changeOriginSeries_apply_le_tsum k l x
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin, nsmul_eq_mul] at ht
    have ht' := NNReal.coe_le_coe.mpr ht
    push_cast at ht'
    calc
      _ ≤ ((k+l).choose l : ℝ)*(‖p (k+l)‖*‖x‖^l) := ht'
      _ ≤ ((k+l).choose l : ℝ)*(4^(k+l)*(1/8:ℝ)^l) := by
        gcongr
        exact rawSeries_bound n _
      _ = _ := by
        rw [← Nat.choose_symm_add, add_comm k l, pow_add]
        have he : (4:ℝ)^l * (1/8:ℝ)^l = (1/2:ℝ)^l := by rw [← mul_pow]; norm_num
        linear_combination ((l+k).choose k : ℝ)*4^k*he
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one k
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left ((4:ℝ)^k)
  change ‖∑' l, p.changeOriginSeries k l (fun _ => x)‖ ≤ _
  apply tsum_of_norm_bounded (g := fun l => ((l+k).choose k : ℝ)*4^k*(1/2:ℝ)^l) _ hc
  have hr : (4:ℝ)^k * (1 / (1 - 1/2 : ℝ)^(k+1)) = 2*8^k := by
    norm_num [div_eq_mul_inv, ← inv_pow]
    rw [show (8:ℝ)=4*2 by norm_num,mul_pow,pow_succ]
    ring
  rw [← hr]
  apply hgeom.congr_fun
  intro l
  ring

section Majorants

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private def Major (p : FormalMultilinearSeries ℝ E F) (a : ℝ) : Prop :=
  ∀ k, ‖p k‖ ≤ a^(k+1)

private def compBound (a b : ℝ) := 2 * b * a^2

private lemma compBound_one {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ compBound a b := by
  unfold compBound
  have := one_le_pow₀ ha (n := 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr this)]

private lemma major_comp {p : FormalMultilinearSeries ℝ E F} {q : FormalMultilinearSeries ℝ F G}
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Major p a) (hq : Major q b) :
    Major (q.comp p) (compBound a b) := by
  intro k
  have h (c : Composition k) : ‖q.compAlongComposition p c‖ ≤ b^(k+1)*a^(2*(k+1)) := by
    calc
      _ ≤ ‖q c.length‖ * ∏ i, ‖p (c.blocksFun i)‖ := q.compAlongComposition_norm p c
      _ ≤ b^(c.length+1) * ∏ i, a^(c.blocksFun i+1) := by
        gcongr with i
        · exact hq _
        · exact hp _
      _ = b^(c.length+1)*a^(k+c.length) := by
        rw [Finset.prod_pow_eq_pow_sum]
        simp [Finset.sum_add_distrib,c.sum_blocksFun]
      _ ≤ _ := by
        have := c.length_le
        gcongr
        omega
  calc
    _ ≤ ∑ c : Composition k, ‖q.compAlongComposition p c‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Composition k, (b^(k+1)*a^(2*(k+1))) := Finset.sum_le_sum fun c _ => h c
    _ = (2:ℝ)^(k-1) * (b^(k+1)*a^(2*(k+1))) := by simp [composition_card]
    _ ≤ (2:ℝ)^(k+1) * (b^(k+1)*a^(2*(k+1))) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := by simp [compBound,mul_pow,pow_mul,mul_assoc]

private lemma major_prod {p : FormalMultilinearSeries ℝ E F} {q : FormalMultilinearSeries ℝ E G}
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Major p a) (hq : Major q b) :
    Major (p.prod q) (max a b) := by
  intro k
  rw [FormalMultilinearSeries.prod, ContinuousMultilinearMap.opNorm_prod]
  apply max_le
  · exact (hp _).trans (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _)
  · exact (hq _).trans (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _)

private lemma bilinear_major (f : E →L[ℝ] F →L[ℝ] G) (hf : ‖f‖ ≤ 1)
    (z : E × F) (hz1 : ‖z.1‖ ≤ 1) (hz2 : ‖z.2‖ ≤ 1) :
    Major (f.fpowerSeriesBilinear z) 2 := by
  have he (a : E) (b : F) : ‖f a b‖ ≤ ‖a‖*‖b‖ := by
    calc
      _ ≤ ‖f a‖ * ‖b‖ := (f a).le_opNorm _
      _ ≤ (‖f‖*‖a‖)*‖b‖ := by gcongr; exact f.le_opNorm _
      _ ≤ (1*‖a‖)*‖b‖ := by gcongr
      _ = _ := by ring
  intro k
  rcases k with _ | _ | _ | k
  · change ‖f.fpowerSeriesBilinear z 0‖ ≤ (2:ℝ)^1
    norm_num1
    simp only [ContinuousLinearMap.fpowerSeriesBilinear_apply_zero, ContinuousMultilinearMap.uncurry0_norm]
    exact (he ..).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (norm_nonneg z.2)])
  · change ‖f.fpowerSeriesBilinear z 1‖ ≤ (2:ℝ)^2
    norm_num1
    simp only [ContinuousLinearMap.fpowerSeriesBilinear_apply_one, LinearIsometryEquiv.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖f z.1 w.2 + f w.1 z.2‖ ≤ _
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖z.1‖*‖w.2‖ + ‖w.1‖*‖z.2‖ := add_le_add (he ..) (he ..)
      _ ≤ 1*‖w‖ + ‖w‖*1 := by
        exact add_le_add (mul_le_mul hz1 (norm_snd_le w) (norm_nonneg _) zero_le_one)
          (mul_le_mul (norm_fst_le w) hz2 (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := by nlinarith [norm_nonneg w]
  · change ‖f.fpowerSeriesBilinear z 2‖ ≤ (2:ℝ)^3
    norm_num1
    rw [ContinuousLinearMap.fpowerSeriesBilinear_apply_two]
    apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
    intro v
    change ‖f (v 0).1 (v 1).2‖ ≤ _
    calc
      _ ≤ _ := he .. 
      _ ≤ ‖v 0‖ * ‖v 1‖ := by gcongr <;> first | apply norm_fst_le | apply norm_snd_le
      _ ≤ _ := by rw [Fin.prod_univ_two]; nlinarith [mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]
  · simp

end Majorants

private def scaler : ℝ → ℝ := fun t => t^(-(1/2 : ℝ))

private lemma scaler_series : ∃ b : ℝ, 1 ≤ b ∧ ∃ q : FormalMultilinearSeries ℝ ℝ ℝ,
    HasFPowerSeriesAt scaler q 1 ∧ Major q b := by
  let q := binomialSeries ℝ (-(1/2 : ℝ))
  have hq : HasFPowerSeriesAt scaler q 1 := by
    change HasFPowerSeriesAt (fun t : ℝ => t^(-(1/2:ℝ))) q 1
    simpa [q] using
      (Real.one_add_rpow_hasFPowerSeriesAt_zero (a:=-(1/2:ℝ))).comp_sub 1
  obtain ⟨r,hr⟩ := hq
  obtain ⟨c,s,hc,hs,h⟩ := q.le_mul_pow_of_radius_pos (hr.r_pos.trans_le hr.r_le)
  let b := max 1 (max c s)
  have hc' : c ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hs' : s ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b,le_max_left _ _,q,⟨r,hr⟩,fun k => (h k).trans ?_⟩
  rw [pow_succ']
  exact mul_le_mul hc' (pow_le_pow_left₀ hs.le hs' _) (pow_nonneg hs.le _) (hc.le.trans hc')

private lemma scaler_sq (a : ℝ) (ha : 0 ≤ a) : scaler (a^2) = a⁻¹ := by
  rw [scaler, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha]

/-- A uniform bound for the Taylor coefficients of the normalized state.
Rescale the unnormalized vector so its value at the expansion point has norm one.
Then the inverse square root always uses the same scalar series centered at one.
The real inner product and scalar multiplication are continuous bilinear maps. -/
private lemma normalized_series {n : ℕ} (x : Pspace n) (hx : ‖x‖ ≤ 1/8) (b : ℝ) (hb : 1 ≤ b)
    (q : FormalMultilinearSeries ℝ ℝ ℝ) (hq : HasFPowerSeriesAt scaler q 1) (hmq : Major q b) :
    ∃ p : FormalMultilinearSeries ℝ (Pspace n) (Fock n), HasFPowerSeriesAt psi p x ∧
      Major p (compBound (max (compBound (compBound 8 2) b) 8) 2) := by
  classical
  have hlt : ‖x‖ < 1/4 := by linarith
  have hn : 1 ≤ ‖raw x‖ := by
    have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
    have hc := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (raw x) 0
    simpa [raw_coords x hlt, Phi, h0] using hc
  let a := ‖raw x‖⁻¹
  have ha0 : 0 < a := inv_pos.mpr (by linarith)
  have ha : a ≤ 1 := inv_le_one_of_one_le₀ hn
  let g : Pspace n → Fock n := a • raw
  let pg := a • (rawSeries n).changeOrigin x
  have hng : ‖g x‖ = 1 := by
    change ‖a • raw x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha0, inv_mul_cancel₀ (by linarith : ‖raw x‖ ≠ 0)]
  have hg : HasFPowerSeriesAt g pg x := by
    apply HasFPowerSeriesAt.const_smul
    have he := ((rawSeries n).hasFPowerSeriesOnBall
      (lt_of_lt_of_le (by norm_num) (raw_radius n))).changeOrigin
        (mem_eball_zero_iff.mp (inside x hlt))
    change HasFPowerSeriesAt (rawSeries n).sum ((rawSeries n).changeOrigin x) x
    simpa only [zero_add] using he.hasFPowerSeriesAt
  have hmg : Major pg 8 := by
    intro k
    change ‖a • (rawSeries n).changeOrigin x k‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha0]
    calc
      _ ≤ 1*(2*8^k) := mul_le_mul ha (shift_bound x hx k) (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [pow_succ]; nlinarith [show (0:ℝ) ≤ 8^k by positivity]
  let L : Fock n →L[ℝ] Fock n →L[ℝ] ℝ := innerSL ℝ
  let gg := (g x,g x)
  let t (y : Pspace n) := ‖g y‖^2
  let pt := (L.fpowerSeriesBilinear gg).comp (pg.prod pg)
  have ht : HasFPowerSeriesAt t pt x := by
    have hh := ((L.hasFPowerSeriesOnBall_bilinear gg).hasFPowerSeriesAt).comp (f := fun y => (g y, g y)) (hg.prod hg)
    have he (y : Pspace n) : L (g y) (g y) = t y  := by
      change innerSL ℝ (E := Fock n) (g y) (g y) = ‖g y‖ ^ 2
      rw [innerSL_apply_apply]
      exact real_inner_self_eq_norm_sq (g y)
    exact hh.congr (Filter.Eventually.of_forall he)
  have hmt : Major pt (compBound 8 2) := by
    apply major_comp (by norm_num) (by norm_num) _ (bilinear_major L (norm_innerSL_le ℝ) gg hng.le hng.le)
    simpa using major_prod (by norm_num) (by norm_num) hmg hmg
  have htx : t x = 1 := by simp [t, hng]
  have hs : HasFPowerSeriesAt (scaler ∘ t) (q.comp pt) x := (htx ▸ hq).comp ht
  have hms := major_comp (compBound_one (by norm_num : (1:ℝ) ≤ 8) (by norm_num : (1:ℝ) ≤ 2)) hb hmt hmq
  let B : ℝ →L[ℝ] Fock n →L[ℝ] Fock n := ContinuousLinearMap.lsmul ℝ ℝ
  let z := ((scaler ∘ t) x, g x)
  let pp := (B.fpowerSeriesBilinear z).comp ((q.comp pt).prod pg)
  have hz : (scaler ∘ t) x = 1 := by simp [Function.comp_apply,htx,scaler]
  refine ⟨pp, ?_, ?_⟩
  · have hh := ((B.hasFPowerSeriesOnBall_bilinear z).hasFPowerSeriesAt).comp (f := fun y => ((scaler ∘ t) y, g y)) (hs.prod hg)
    apply hh.congr
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hlt] with y hy
    change scaler (‖g y‖^2) • g y = psi y
    rw [scaler_sq _ (norm_nonneg _), psi_normalized y hy]
    change ‖a • raw y‖⁻¹ • (a • raw y) = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha0, mul_inv_rev, smul_smul,
      mul_assoc, inv_mul_cancel₀ ha0.ne', mul_one]
  · apply major_comp (le_max_of_le_right (by norm_num : (1:ℝ) ≤ 8)) (by norm_num)
    · apply major_prod _ (by norm_num) hms hmg
      exact compBound_one (compBound_one (by norm_num) (by norm_num)) hb
    · apply bilinear_major B ContinuousLinearMap.opNorm_lsmul_le z _ hng.le
      change ‖(scaler ∘ t) x‖ ≤ 1
      rw [hz]
      norm_num


end
end BargmannDerivatives

open BargmannDerivatives

theorem solution : ∃ C_D : ℝ, ∀ (n k : ℕ), 1 ≤ k → ∀ θ : Pspace n, ‖θ‖ ≤ 1 / 8 →
    ContDiffAt ℝ k (psi (n := n)) θ ∧
    ∀ h : Fin k → Pspace n,
      ‖iteratedFDeriv ℝ k (psi (n := n)) θ h‖ ≤ C_D ^ k * (k.factorial : ℝ) * ∏ i, ‖h i‖ := by
  classical
  obtain ⟨b,hb,q,hq,hmq⟩ := scaler_series
  let D := compBound (max (compBound (compBound 8 2) b) 8) 2
  have hD : 1 ≤ D := compBound_one (le_max_of_le_right (by norm_num)) (by norm_num)
  refine ⟨D^2, ?_⟩
  intro n k hk θ hθ
  obtain ⟨p,hp,hmp⟩ := normalized_series θ hθ b hb q hq hmq
  refine ⟨smooth_psi θ (by linarith) k, fun h => ?_⟩
  obtain ⟨r,hr⟩ := hp
  rw [hr.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ‖p k (fun i => h (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin k), (D^(k+1) * ∏ i, ‖h i‖) := by
      apply Finset.sum_le_sum
      intro σ _
      exact ((p k).le_opNorm _).trans (by
        rw [Equiv.prod_comp σ (fun i => ‖h i‖)]
        gcongr
        exact hmp k)
    _ = k.factorial*(D^(k+1)*∏ i, ‖h i‖) := by simp [Fintype.card_perm]
    _ ≤ k.factorial*(D^(2*k)*∏ i, ‖h i‖) := by
      gcongr
      omega
    _ = _ := by rw [pow_mul]; ring
