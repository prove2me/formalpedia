-- Prove2me | solution 1 for SFHeisGap.fact_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:58:42.809477+00:00
-- url     : https://prove2.me/submissions/49de9877-2edc-44a5-a70c-34a15c512fdf

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian
import Theorems.hex_1b.hex_60.Thm_LeeYangGap_SpectralGap_bond_exp_LY
import Theorems.hex_9f.hex_23.Thm_LeeYangGap_SpectralGap_asano_product
import Theorems.hex_b7.hex_17.Thm_LeeYangTensors_corollary_1
import Theorems.hex_8c.hex_66.Thm_QEC_Semantics_tendsto_lieTrotter

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W18
open SFHeisGap Filter Topology

/-! ## Generating polynomial of a flattened operator -/

theorem genPoly_flatten {n : ℕ} (K : QOp n) (v : Fin (n + n) → ℂ) :
    genPoly (flatten K) v = ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
      K x y * (∏ i, v (Fin.castAdd n i) ^ (x i).val) * ∏ i, v (Fin.natAdd n i) ^ (y i).val := by
  unfold genPoly flatten
  rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv n n).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, Fin.prod_univ_add,
    mul_assoc]

theorem ly_iff_lyg {n : ℕ} (K : QOp n) :
    IsLY 1 (flatten K) ↔ LeeYangGap.SpectralGap.IsLY K := by
  constructor
  · intro h z w hz hw
    have := h (Fin.append z w) (by
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro i; rw [Fin.append_left]; exact hz i
      · intro i; rw [Fin.append_right]; exact hw i)
    rw [genPoly_flatten] at this
    simp only [Fin.append_left, Fin.append_right] at this
    exact this
  · intro h v hv
    rw [genPoly_flatten]
    exact h (fun i => v (Fin.castAdd n i)) (fun i => v (Fin.natAdd n i)) (fun i => hv _)
      (fun i => hv _)

theorem genPoly_eq_lyt {m : ℕ} (ψ : SFHeisGap.Tensor m) (z : Fin m → ℂ) :
    SFHeisGap.genPoly ψ z = LeeYangTensors.genPoly ψ z := by
  unfold SFHeisGap.genPoly LeeYangTensors.genPoly
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  generalize x a = b
  fin_cases b <;> simp

theorem ly_iff_lyt {m : ℕ} (ψ : SFHeisGap.Tensor m) :
    SFHeisGap.IsLY 1 ψ ↔ LeeYangTensors.IsLYn (fun _ => (1 : ℝ)) ψ := by
  unfold SFHeisGap.IsLY SFHeisGap.IsLYn LeeYangTensors.IsLYn
  simp only [genPoly_eq_lyt]
  constructor
  · intro h; exact ⟨fun _ => one_pos, h⟩
  · intro h; exact h.2

theorem ly_zero_iff (K : QOp 0) : IsLY 1 (flatten K) ↔ ∀ x y : Fin 0 → Fin 2, K x y ≠ 0 := by
  unfold IsLY IsLYn
  simp only [genPoly_flatten, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Fintype.sum_unique, Fintype.sum_unique]
  constructor
  · intro h x y
    have h1 := h (fun _ => 0) (fun j => j.elim0)
    convert h1 using 2
  · intro h _ _; exact h _ _

theorem flatten_ne_zero {n : ℕ} {K : QOp n} (hK : K ≠ 0) : flatten K ≠ 0 := by
  intro h
  apply hK
  ext x y
  have := congrFun h (Fin.append x y)
  simp only [flatten, Fin.append_left, Fin.append_right, Pi.zero_apply] at this
  exact this

/-- Closure of `LY(1)` operators under entrywise limits (to a nonzero limit). -/
theorem ly_limit {n : ℕ} (Ks : ℕ → QOp n) (K : QOp n)
    (hlim : ∀ x y, Tendsto (fun j => Ks j x y) atTop (𝓝 (K x y)))
    (hLY : ∀ j, IsLY 1 (flatten (Ks j))) (hK : K ≠ 0) : IsLY 1 (flatten K) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [ly_zero_iff]
    intro x y h0
    apply hK
    ext x' y'
    rw [Subsingleton.elim x' x, Subsingleton.elim y' y, h0]
    rfl
  · rw [ly_iff_lyt]
    apply LeeYangTensors.corollary_1 (n := n + n) (by omega) _ (fun j => flatten (Ks j)) (flatten K)
    · intro w; exact hlim _ _
    · intro j _; exact (ly_iff_lyt _).1 (hLY j)
    · exact flatten_ne_zero hK

theorem ly_smul {n : ℕ} (c : ℂ) (hc : c ≠ 0) (K : QOp n) (hK : IsLY 1 (flatten K)) :
    IsLY 1 (flatten (c • K)) := by
  intro v hv
  have : genPoly (flatten (c • K)) v = c * genPoly (flatten K) v := by
    unfold genPoly flatten
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [Matrix.smul_apply, mul_assoc]
  rw [this]
  exact mul_ne_zero hc (hK v hv)


/-! ## Products -/

theorem ly_mul {n : ℕ} (P Q : QOp n) (hP : IsLY 1 (flatten P)) (hQ : IsLY 1 (flatten Q))
    (hPQ : P * Q ≠ 0) : IsLY 1 (flatten (P * Q)) := by
  have hP' := (ly_iff_lyg P).1 hP
  have hQ' := (ly_iff_lyg Q).1 hQ
  set y : ℕ → Fin n → ℂ := fun j _ => ((1 - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) with hy
  have hyn : ∀ j i, ‖y j i‖ < 1 := by
    intro j i
    simp only [hy, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [abs_lt]; constructor <;> linarith
  have hylim : ∀ i, Tendsto (fun j => y j i) atTop (𝓝 1) := by
    intro i
    have h0 : Tendsto (fun j : ℕ => (1 : ℝ) - 1 / ((j : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h0
    have := (Complex.continuous_ofReal.tendsto 1).comp h0
    simpa [hy, Function.comp_def] using this
  apply ly_limit (fun j => P * LeeYangGap.SpectralGap.diagWeight (y j) * Q) (P * Q)
  · intro x z
    have e : ∀ j, (P * LeeYangGap.SpectralGap.diagWeight (y j) * Q) x z =
        ∑ a, P x a * (∏ i, y j i ^ (a i).val) * Q a z := by
      intro j
      rw [Matrix.mul_apply]
      simp only [LeeYangGap.SpectralGap.diagWeight, Matrix.mul_diagonal]
    have e2 : (P * Q) x z = ∑ a, P x a * (∏ i : Fin n, (1 : ℂ) ^ (a i).val) * Q a z := by
      simp only [Matrix.mul_apply, one_pow, Finset.prod_const_one, mul_one]
    rw [e2]
    refine Tendsto.congr (fun j => (e j).symm) ?_
    apply tendsto_finsetSum
    intro a _
    refine Tendsto.mul ?_ tendsto_const_nhds
    refine Tendsto.mul tendsto_const_nhds ?_
    exact tendsto_finsetProd _ (fun i _ => (hylim i).pow _)
  · intro j
    exact (ly_iff_lyg _).2 (LeeYangGap.SpectralGap.asano_product P Q hP' hQ' (y j) (hyn j))
  · exact hPQ

/-! ## Product operators (Kronecker products of single-qubit matrices) -/

/-- `⊗_k M_k`: the operator with entries `∏_k (M_k)_{x_k y_k}`. -/
def prodOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => ∏ k, M k (x k) (y k)

theorem prodOp_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp M * prodOp N = prodOp (fun k => M k * N k) := by
  ext x y
  simp only [prodOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem prodOp_one {n : ℕ} : prodOp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [prodOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext funext_iff.symm

theorem prodOp_conjTranspose {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp M)ᴴ = prodOp (fun k => (M k)ᴴ) := by
  ext x y
  simp only [prodOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-- The two-variable polynomial of a single-qubit matrix. -/
def sitePoly (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : ℂ) : ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, U a b * z ^ a.val * w ^ b.val

theorem sitePoly_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : ℂ) :
    sitePoly U z w = U 0 0 + U 0 1 * w + U 1 0 * z + U 1 1 * z * w := by
  simp [sitePoly, Fin.sum_univ_two]
  ring

theorem genPoly_prodOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (v : Fin (n + n) → ℂ) :
    genPoly (flatten (prodOp M)) v =
      ∏ k, sitePoly (M k) (v (Fin.castAdd n k)) (v (Fin.natAdd n k)) := by
  rw [genPoly_flatten]
  simp only [prodOp, Matrix.of_apply]
  have hR : ∏ k, sitePoly (M k) (v (Fin.castAdd n k)) (v (Fin.natAdd n k)) =
      ∑ p : Fin n → Fin 2 × Fin 2, ∏ k, (M k (p k).1 (p k).2 * v (Fin.castAdd n k) ^ (p k).1.val *
        v (Fin.natAdd n k) ^ (p k).2.val) := by
    unfold sitePoly
    simp only [← Fintype.sum_prod_type']
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hR]
  simp only [← Fintype.sum_prod_type']
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Finset.prod_mul_distrib]

theorem ly_prodOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ k z w, ‖z‖ < 1 → ‖w‖ < 1 → sitePoly (M k) z w ≠ 0) :
    IsLY 1 (flatten (prodOp M)) := by
  intro v hv
  rw [genPoly_prodOp]
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact hM k _ _ (hv _) (hv _)

theorem sitePoly_one_ne_zero (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    sitePoly 1 z w ≠ 0 := by
  rw [sitePoly_eq]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), zero_mul, add_zero, one_mul]
  intro h
  have h1 : z * w = -1 := by linear_combination h
  have h2 : ‖z * w‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by linarith
  rw [h1, norm_neg, norm_one] at h2
  exact lt_irrefl _ h2

theorem ly_one {n : ℕ} : IsLY 1 (flatten (1 : QOp n)) := by
  rw [← prodOp_one]
  exact ly_prodOp _ (fun k z w hz hw => sitePoly_one_ne_zero z w hz hw)


/-! ## A criterion for single-qubit matrices -/

theorem real_crit (a d p q x y : ℝ) (had : d ≤ a) (hd : 0 < d) (hdet : p * p + q * q < a * d)
    (hz : x * x + y * y < 1) :
    (p + d * x) * (p + d * x) + (q + d * y) * (q + d * y) <
      (a + (p * x + q * y)) * (a + (p * x + q * y)) + (p * y - q * x) * (p * y - q * x) := by
  set m := Real.sqrt (p * p + q * q) with hm
  set u := Real.sqrt (x * x + y * y) with hu
  have hm2 : m ^ 2 = p * p + q * q := Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hu2 : u ^ 2 = x * x + y * y := Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u < 1 := by
    rw [hu, Real.sqrt_lt' one_pos]; linarith
  have hcs : -(m * u) ≤ p * x + q * y := by
    have h1 : (p * x + q * y) ^ 2 ≤ (m * u) ^ 2 := by
      rw [mul_pow, hm2, hu2]; nlinarith [sq_nonneg (p * y - q * x)]
    have h2 : 0 ≤ m * u := mul_nonneg hm0 hu0
    have := abs_le_of_sq_le_sq' h1 h2
    linarith [this.1]
  have ham : m < a := by nlinarith
  have hadm : 2 * m < a + d := by nlinarith [sq_nonneg (a - d)]
  have f1 : 0 < (a + m) - (d + m) * u := by nlinarith
  have f2 : 0 < (a - m) + (d - m) * u := by nlinarith
  have hprod := mul_pos f1 f2
  have hcs2 : 0 ≤ (a - d) * (p * x + q * y + m * u) :=
    mul_nonneg (by linarith) (by linarith)
  have iden : (a + (p * x + q * y)) * (a + (p * x + q * y)) + (p * y - q * x) * (p * y - q * x) -
      ((p + d * x) * (p + d * x) + (q + d * y) * (q + d * y)) =
      ((a + m) - (d + m) * u) * ((a - m) + (d - m) * u) + 2 * ((a - d) * (p * x + q * y + m * u)) +
        (m ^ 2 - (p * p + q * q)) * (1 - u ^ 2) + (u ^ 2 - (x * x + y * y)) * (d ^ 2 - (p * p + q * q)) := by
    ring
  rw [hm2, hu2] at iden
  linarith

theorem site_crit (a d : ℝ) (b : ℂ) (had : d ≤ a) (hd : 0 < d) (hdet : ‖b‖ ^ 2 < a * d)
    (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (a : ℂ) + b * w + (starRingEnd ℂ b) * z + (d : ℂ) * z * w ≠ 0 := by
  have hlt : ‖b + (d : ℂ) * z‖ < ‖(a : ℂ) + (starRingEnd ℂ b) * z‖ := by
    have key : ‖b + (d : ℂ) * z‖ ^ 2 < ‖(a : ℂ) + (starRingEnd ℂ b) * z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      rw [Complex.sq_norm, Complex.normSq_apply] at hdet
      have hz2 : z.re * z.re + z.im * z.im < 1 := by
        have h := hz
        rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at h
        exact h
      have := real_crit a d b.re b.im z.re z.im had hd hdet hz2
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      nlinarith [this]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key
  intro h
  have e : (a : ℂ) + (starRingEnd ℂ b) * z = -((b + (d : ℂ) * z) * w) := by linear_combination h
  have : ‖(a : ℂ) + (starRingEnd ℂ b) * z‖ ≤ ‖b + (d : ℂ) * z‖ := by
    rw [e, norm_neg, norm_mul]
    calc ‖b + (d : ℂ) * z‖ * ‖w‖ ≤ ‖b + (d : ℂ) * z‖ * 1 := by gcongr
      _ = ‖b + (d : ℂ) * z‖ := mul_one _
  linarith

/-! ## Single-qubit operators as product operators -/

theorem onQubit_eq_prodOp {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i U = prodOp (fun k => if k = i then U else 1) := by
  ext x y
  simp only [onQubit, prodOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_pos rfl]
  have hrest : ∏ k ∈ Finset.univ.erase i, (if k = i then U else 1) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i, (if x k = y k then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.ne_of_mem_erase hk), Matrix.one_apply]
  rw [hrest, Finset.prod_boole]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exfalso; apply h2; intro k hk; exact h1 k (Finset.ne_of_mem_erase hk)
  · exfalso; apply h1; intro k hk; exact h2 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  · rw [mul_zero]

theorem onQubit_mul {n : ℕ} (i : Fin n) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i U * onQubit i V = onQubit i (U * V) := by
  rw [onQubit_eq_prodOp, onQubit_eq_prodOp, onQubit_eq_prodOp, prodOp_mul]
  congr 1
  funext k
  split_ifs <;> simp

theorem onQubit_one {n : ℕ} (i : Fin n) : onQubit i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [onQubit_eq_prodOp, ← prodOp_one]
  congr 1
  funext k
  split_ifs <;> rfl

theorem onQubit_diagonal {n : ℕ} (i : Fin n) (d : Fin 2 → ℂ) :
    onQubit i (Matrix.diagonal d) = Matrix.diagonal (fun x => d (x i)) := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso; apply hxy; funext k
      by_cases hk : k = i
      · rw [hk]; exact h2
      · exact h1 k hk
    · rfl
    · rfl

theorem ly_onQubit {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ z w, ‖z‖ < 1 → ‖w‖ < 1 → sitePoly U z w ≠ 0) : IsLY 1 (flatten (onQubit i U)) := by
  rw [onQubit_eq_prodOp]
  apply ly_prodOp
  intro k z w hz hw
  split_ifs
  · exact hU z w hz hw
  · exact sitePoly_one_ne_zero z w hz hw

/-- Exponential of a single-qubit operator given by a diagonalization `W * diagonal d * W'`. -/
theorem exp_onQubit_conj {n : ℕ} (i : Fin n) (W W' : Matrix (Fin 2) (Fin 2) ℂ) (hW : W * W' = 1)
    (hW' : W' * W = 1) (d : Fin 2 → ℂ) (s : ℂ) :
    NormedSpace.exp (s • onQubit i (W * Matrix.diagonal d * W')) =
      onQubit i (W * Matrix.diagonal (fun a => Complex.exp (s * d a)) * W') := by
  have hW1 : onQubit i W * onQubit i W' = 1 := by rw [onQubit_mul, hW, onQubit_one]
  have hW2 : onQubit i W' * onQubit i W = 1 := by rw [onQubit_mul, hW', onQubit_one]
  have hU : IsUnit (onQubit i W) := ⟨⟨_, _, hW1, hW2⟩, rfl⟩
  have hinv : (onQubit i W)⁻¹ = onQubit i W' := Matrix.inv_eq_right_inv hW1
  rw [← onQubit_mul, ← onQubit_mul, ← onQubit_mul, ← onQubit_mul, ← hinv]
  have e1 : s • (onQubit i W * onQubit i (Matrix.diagonal d) * (onQubit i W)⁻¹) =
      onQubit i W * (s • onQubit i (Matrix.diagonal d)) * (onQubit i W)⁻¹ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [e1, Matrix.exp_conj _ _ hU]
  congr 2
  rw [onQubit_diagonal, onQubit_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rfl


/-! ## Exponentials of single-qubit Pauli terms -/

/-- Unnormalized Hadamard and its inverse. -/
def Hd : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
noncomputable def Hd' : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
/-- The matrix diagonalizing `Y`, and its inverse. -/
def SH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]
noncomputable def SH' : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, -Complex.I / 2; 1 / 2, Complex.I / 2]
/-- The eigenvalues `(1, -1)`. -/
def pm : Fin 2 → ℂ := ![1, -1]

theorem conj_diag_apply (W W' : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (a b : Fin 2) :
    (W * Matrix.diagonal v * W') a b = W a 0 * v 0 * W' 0 b + W a 1 * v 1 * W' 1 b := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]

theorem Hd_mul : Hd * Hd' = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Hd, Hd', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem Hd_mul' : Hd' * Hd = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Hd, Hd', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem SH_mul : SH * SH' = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SH, SH', Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
theorem SH_mul' : SH' * SH = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SH, SH', Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem pauliX_eq : pauliX = Hd * Matrix.diagonal pm * Hd' := by
  ext i j; rw [conj_diag_apply]; fin_cases i <;> fin_cases j <;> simp [pauliX, Hd, Hd', pm] <;> ring
theorem pauliY_eq : pauliY = SH * Matrix.diagonal pm * SH' := by
  ext i j; rw [conj_diag_apply]; fin_cases i <;> fin_cases j <;> simp [pauliY, SH, SH', pm] <;> ring
theorem pauliZ_eq : pauliZ = 1 * Matrix.diagonal pm * 1 := by
  rw [Matrix.one_mul, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pm]

theorem cexp_pm (r : ℝ) (a : Fin 2) :
    Complex.exp ((r : ℂ) * pm a) = if a = 0 then ((Real.exp r : ℝ) : ℂ) else ((Real.exp (-r) : ℝ) : ℂ) := by
  fin_cases a <;> simp [pm, Complex.ofReal_exp]

theorem exp_mul_exp_neg (r : ℝ) : Real.exp r * Real.exp (-r) = 1 := by
  rw [← Real.exp_add]; simp

theorem sitePoly_X (r : ℝ) (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    sitePoly (Hd * Matrix.diagonal (fun a => Complex.exp ((r : ℂ) * pm a)) * Hd') z w ≠ 0 := by
  set A : ℝ := (Real.exp r + Real.exp (-r)) / 2 with hA
  set B : ℝ := (Real.exp r - Real.exp (-r)) / 2 with hB
  have e : sitePoly (Hd * Matrix.diagonal (fun a => Complex.exp ((r : ℂ) * pm a)) * Hd') z w =
      (A : ℂ) + (B : ℂ) * w + (starRingEnd ℂ (B : ℂ)) * z + (A : ℂ) * z * w := by
    rw [sitePoly_eq]
    simp only [conj_diag_apply, cexp_pm, Complex.conj_ofReal, hA, hB]
    simp [Hd, Hd']
    push_cast
    ring
  rw [e]
  have h1 := exp_mul_exp_neg r
  have hp := Real.exp_pos r
  have hq := Real.exp_pos (-r)
  apply site_crit A A (B : ℂ) le_rfl (by rw [hA]; positivity) _ z w hz hw
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hA, hB]
  nlinarith

theorem sitePoly_Y (r : ℝ) (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    sitePoly (SH * Matrix.diagonal (fun a => Complex.exp ((r : ℂ) * pm a)) * SH') z w ≠ 0 := by
  set A : ℝ := (Real.exp r + Real.exp (-r)) / 2 with hA
  set B : ℝ := (Real.exp r - Real.exp (-r)) / 2 with hB
  have e : sitePoly (SH * Matrix.diagonal (fun a => Complex.exp ((r : ℂ) * pm a)) * SH') z w =
      (A : ℂ) + (-Complex.I * (B : ℂ)) * w + (starRingEnd ℂ (-Complex.I * (B : ℂ))) * z +
        (A : ℂ) * z * w := by
    rw [sitePoly_eq]
    simp only [conj_diag_apply, cexp_pm, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hA, hB]
    simp [SH, SH']
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [e]
  have h1 := exp_mul_exp_neg r
  have hp := Real.exp_pos r
  have hq := Real.exp_pos (-r)
  apply site_crit A A _ le_rfl (by rw [hA]; positivity) _ z w hz hw
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hA, hB]
  nlinarith

theorem sitePoly_Z (r : ℝ) (hr : 0 ≤ r) (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    sitePoly (1 * Matrix.diagonal (fun a => Complex.exp ((r : ℂ) * pm a)) * 1) z w ≠ 0 := by
  have e : sitePoly (1 * Matrix.diagonal (fun a => Complex.exp ((r : ℂ) * pm a)) * 1) z w =
      ((Real.exp r : ℝ) : ℂ) + (0 : ℂ) * w + (starRingEnd ℂ (0 : ℂ)) * z +
        ((Real.exp (-r) : ℝ) : ℂ) * z * w := by
    rw [sitePoly_eq]
    simp only [conj_diag_apply, cexp_pm]
    simp
  rw [e]
  have h1 := exp_mul_exp_neg r
  apply site_crit _ _ 0 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _) _ z w hz hw
  rw [norm_zero]
  nlinarith [Real.exp_pos r, Real.exp_pos (-r)]


/-! ## Generators whose exponentials are Lee-Yang -/

/-- `A` is a good generator if `e^{-tA} ∈ LY(1)` for every `t ≥ 0`. -/
def GoodGen {n : ℕ} (A : QOp n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsLY 1 (flatten (NormedSpace.exp (-(t : ℂ) • A)))

theorem ly_pow {n : ℕ} (P : QOp n) (hP : IsLY 1 (flatten P)) (hU : IsUnit P) (m : ℕ) :
    IsLY 1 (flatten (P ^ m)) := by
  induction m with
  | zero => rw [pow_zero]; exact ly_one
  | succ k ih => rw [pow_succ]; exact ly_mul _ _ ih hP ((hU.pow k).mul hU).ne_zero

theorem goodGen_zero {n : ℕ} : GoodGen (0 : QOp n) := by
  intro t _
  rw [smul_zero, NormedSpace.exp_zero]
  exact ly_one

theorem goodGen_add {n : ℕ} {A B : QOp n} (hA : GoodGen A) (hB : GoodGen B) :
    GoodGen (A + B) := by
  intro t ht
  have hT := QEC.Semantics.tendsto_lieTrotter (-(t : ℂ) • A) (-(t : ℂ) • B)
  rw [← smul_add] at hT
  refine ly_limit _ _ (fun x y => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hT x)) y) ?_
    (Matrix.isUnit_exp _).ne_zero
  intro m
  have e : ∀ C : QOp n, ((m : ℂ)⁻¹) • (-(t : ℂ) • C) = -((t / m : ℝ) : ℂ) • C := by
    intro C
    rw [smul_smul]
    congr 1
    push_cast
    ring
  simp only [QEC.Semantics.lieTrotterStep, e]
  have htm : 0 ≤ t / m := div_nonneg ht (Nat.cast_nonneg m)
  have hU := (Matrix.isUnit_exp (-((t / m : ℝ) : ℂ) • A)).mul
    (Matrix.isUnit_exp (-((t / m : ℝ) : ℂ) • B))
  exact ly_pow _ (ly_mul _ _ (hA _ htm) (hB _ htm) hU.ne_zero) hU m

theorem goodGen_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QOp n)
    (hf : ∀ i ∈ s, GoodGen (f i)) : GoodGen (∑ i ∈ s, f i) :=
  Finset.sum_induction f GoodGen (fun _ _ => goodGen_add) goodGen_zero hf

theorem goodGen_X {n : ℕ} (i : Fin n) (c : ℝ) : GoodGen ((c : ℂ) • onQubit i pauliX) := by
  intro t ht
  rw [smul_smul, pauliX_eq]
  have e : -(t : ℂ) * (c : ℂ) = ((-(t * c) : ℝ) : ℂ) := by push_cast; ring
  rw [e, exp_onQubit_conj i Hd Hd' Hd_mul Hd_mul' pm]
  exact ly_onQubit i _ (fun z w hz hw => sitePoly_X _ z w hz hw)

theorem goodGen_Y {n : ℕ} (i : Fin n) (c : ℝ) : GoodGen ((c : ℂ) • onQubit i pauliY) := by
  intro t ht
  rw [smul_smul, pauliY_eq]
  have e : -(t : ℂ) * (c : ℂ) = ((-(t * c) : ℝ) : ℂ) := by push_cast; ring
  rw [e, exp_onQubit_conj i SH SH' SH_mul SH_mul' pm]
  exact ly_onQubit i _ (fun z w hz hw => sitePoly_Y _ z w hz hw)

theorem goodGen_Z {n : ℕ} (i : Fin n) (c : ℝ) (hc : c ≤ 0) :
    GoodGen ((c : ℂ) • onQubit i pauliZ) := by
  intro t ht
  rw [smul_smul, pauliZ_eq]
  have e : -(t : ℂ) * (c : ℂ) = ((-(t * c) : ℝ) : ℂ) := by push_cast; ring
  rw [e, exp_onQubit_conj i 1 1 (Matrix.mul_one 1) (Matrix.mul_one 1) pm]
  exact ly_onQubit i _ (fun z w hz hw => sitePoly_Z _ (by nlinarith) z w hz hw)

/-! ## Singular values of real 2×2 matrices -/

theorem opnorm_ge {M : Matrix (Fin 2) (Fin 2) ℝ} (v : Fin 2 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hv : v ≠ 0) (h : (M *ᵥ v) 0 ^ 2 + (M *ᵥ v) 1 ^ 2 = c ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) :
    c ≤ ‖M‖ := by
  have key := Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv (Fin 2) ℝ).symm v)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at key
  have e1 : ∀ w : Fin 2 → ℝ, ((EuclideanSpace.equiv (Fin 2) ℝ).symm w).ofLp = w := fun w => rfl
  simp only [Fin.sum_univ_two, e1, Real.norm_eq_abs, sq_abs] at key
  rw [h] at key
  have hS : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hneg
    apply hv
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    funext i; fin_cases i <;> simp [h0, h1]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at key
  have hpos := Real.sqrt_pos.2 hS
  nlinarith

theorem sv_aux (a b c d R1 R2 : ℝ) (hR1 : R1 ^ 2 = ((a + d) / 2) ^ 2 + ((b - c) / 2) ^ 2)
    (hR2 : R2 ^ 2 = ((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2) (h1 : 0 ≤ R1) (h2 : 0 ≤ R2) :
    R2 + R1 ≤ ‖!![a, b; c, d]‖ := by
  set P := (a + d) / 2 with hP
  set Q := (b - c) / 2 with hQ
  set U := (a - d) / 2 with hU
  set V := (b + c) / 2 with hV
  have ha : a = P + U := by rw [hP, hU]; ring
  have hb : b = Q + V := by rw [hQ, hV]; ring
  have hc : c = V - Q := by rw [hQ, hV]; ring
  have hd : d = P - U := by rw [hP, hU]; ring
  by_cases hdeg : P * U - Q * V + R1 * R2 = 0 ∧ P * V + Q * U = 0
  · apply opnorm_ge ![0, 1] (R2 + R1) (by positivity)
    · intro h; have := congrFun h 1; simp at this
    · simp
      rw [hb, hd]
      linear_combination (-1 : ℝ) * hR1 + (-1 : ℝ) * hR2 + (-2 : ℝ) * hdeg.1
  · apply opnorm_ge ![P * U - Q * V + R1 * R2, P * V + Q * U] (R2 + R1) (by positivity)
    · intro h
      apply hdeg
      have h0 := congrFun h 0
      have h1' := congrFun h 1
      simp at h0 h1'
      exact ⟨h0, h1'⟩
    · simp
      rw [ha, hb, hc, hd]
      linear_combination
        (-((P * U - Q * V + R1 * R2) ^ 2 + (P * V + Q * U) ^ 2) -
          2 * (P * U - Q * V + R1 * R2) * R2 ^ 2) * hR1 +
        (-((P * U - Q * V + R1 * R2) ^ 2 + (P * V + Q * U) ^ 2) -
          2 * (P * U - Q * V + R1 * R2) * (P ^ 2 + Q ^ 2)) * hR2

theorem sv_le_norm (a b c d : ℝ) :
    (1 / 2) * Real.sqrt ((a - d) ^ 2 + (b + c) ^ 2) + (1 / 2) * Real.sqrt ((a + d) ^ 2 + (b - c) ^ 2) ≤
      ‖!![a, b; c, d]‖ := by
  apply sv_aux
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  · positivity
  · positivity

/-! ## Bonds -/

theorem atSite_eq {n : ℕ} (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    LeeYangGap.SpectralGap.atSite i A = onQubit i A := by
  ext x y
  simp only [LeeYangGap.SpectralGap.atSite, onQubit, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro j _
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd (h j h1) h2
  · push_neg at h
    obtain ⟨k, hk, hxy⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
    rw [if_neg hk, if_neg hxy]

theorem dX : DrezetGHZ.pauliX = pauliX := rfl
theorem dY : DrezetGHZ.pauliY = pauliY := rfl
theorem dZ : DrezetGHZ.pauliZ = pauliZ := rfl

/-- The bond of the Rayudu-Takahashi model attached to an edge `(i, j)` of `D`. -/
def toBond {n : ℕ} (D : HeisData n) (i j : Fin n) (hij : i ≠ j) :
    LeeYangGap.SpectralGap.Bond n :=
  ⟨i, j, hij, D.Jz i j, -D.Jxx i j, -D.Jyy i j, -D.Jxy i j, -D.Jyx i j⟩

theorem bondHam_eq {n : ℕ} (D : HeisData n) (i j : Fin n) (hij : i ≠ j) :
    LeeYangGap.SpectralGap.bondHamiltonian (toBond D i j hij) = -D.bondTerm i j := by
  simp only [LeeYangGap.SpectralGap.bondHamiltonian, toBond, LeeYangGap.SpectralGap.X,
    LeeYangGap.SpectralGap.Y, LeeYangGap.SpectralGap.Z, atSite_eq, HeisData.bondTerm, dX, dY, dZ]
  push_cast
  simp only [neg_smul]
  abel

theorem admissible_of_SF {n : ℕ} (D : HeisData n) (i j : Fin n) (hij : i ≠ j)
    (h : ‖D.couplingMat i j‖ ≤ D.Jz i j) : (toBond D i j hij).Admissible := by
  unfold LeeYangGap.SpectralGap.Bond.Admissible toBond
  have h2 := sv_le_norm (D.Jxx i j) (D.Jxy i j) (D.Jyx i j) (D.Jyy i j)
  unfold HeisData.couplingMat at h
  have e1 : (-D.Jxx i j - -D.Jyy i j) ^ 2 + (-D.Jxy i j + -D.Jyx i j) ^ 2 =
      (D.Jxx i j - D.Jyy i j) ^ 2 + (D.Jxy i j + D.Jyx i j) ^ 2 := by ring
  have e2 : (-D.Jxx i j + -D.Jyy i j) ^ 2 + (-D.Jxy i j - -D.Jyx i j) ^ 2 =
      (D.Jxx i j + D.Jyy i j) ^ 2 + (D.Jxy i j - D.Jyx i j) ^ 2 := by ring
  simp only
  rw [e1, e2]
  linarith

theorem goodGen_bond {n : ℕ} (D : HeisData n) (i j : Fin n) (hij : i ≠ j)
    (h : ‖D.couplingMat i j‖ ≤ D.Jz i j) : GoodGen (-D.bondTerm i j) := by
  intro t ht
  have hb := admissible_of_SF D i j hij h
  rw [← bondHam_eq D i j hij]
  have hLY : ∀ k : ℕ, IsLY 1 (flatten (LeeYangGap.SpectralGap.mexp
      ((-t : ℂ) • LeeYangGap.SpectralGap.bondHamiltonian (toBond D i j hij)) +
      (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) • LeeYangGap.SpectralGap.bondParityProj (toBond D i j hij))) :=
    fun k => (ly_iff_lyg _).2 (LeeYangGap.SpectralGap.bond_exp_LY _ hb t _ ht (by positivity))
  refine ly_limit _ _ ?_ hLY (Matrix.isUnit_exp _).ne_zero
  intro x y
  have h0 : Tendsto (fun k : ℕ => (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (tendsto_const_nhds (x := (LeeYangGap.SpectralGap.mexp
      ((-t : ℂ) • LeeYangGap.SpectralGap.bondHamiltonian (toBond D i j hij))) x y)).add
    (h0.mul (tendsto_const_nhds (x := LeeYangGap.SpectralGap.bondParityProj (toBond D i j hij) x y)))
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
  refine h1.congr (fun k => ?_)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]


/-! ## The Suzuki-Fisher Hamiltonian -/

theorem ham_decomp {n : ℕ} (D : HeisData n) :
    D.ham = (∑ p ∈ D.edges, -D.bondTerm p.1 p.2) +
      ∑ i : Fin n, ((((-D.μx i) : ℝ) : ℂ) • onQubit i pauliX + (((-D.μy i) : ℝ) : ℂ) • onQubit i pauliY
        + (((-D.μz i) : ℝ) : ℂ) • onQubit i pauliZ) := by
  unfold HeisData.ham
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  simp only [neg_smul, neg_add]

theorem goodGen_ham {n : ℕ} (D : HeisData n) (hD : D.IsSF) : GoodGen D.ham := by
  rw [ham_decomp]
  apply goodGen_add
  · apply goodGen_sum
    intro p hp
    have hp' : p.1 < p.2 ∧ D.G.Adj p.1 p.2 := by
      classical
      simpa [HeisData.edges] using hp
    exact goodGen_bond D p.1 p.2 (ne_of_lt hp'.1) (hD.1 p hp)
  · apply goodGen_sum
    intro i _
    exact goodGen_add (goodGen_add (goodGen_X i _) (goodGen_Y i _))
      (goodGen_Z i _ (by linarith [hD.2 i]))

/-! ## Hermiticity and the partition function -/

theorem onQubit_conjTranspose {n : ℕ} (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit i P)ᴴ = onQubit i Pᴴ := by
  rw [onQubit_eq_prodOp, onQubit_eq_prodOp, prodOp_conjTranspose]
  congr 1
  funext k
  split_ifs <;> simp

theorem onQubit_comm {n : ℕ} (i j : Fin n) (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i P * onQubit j Q = onQubit j Q * onQubit i P := by
  rw [onQubit_eq_prodOp, onQubit_eq_prodOp, prodOp_mul, prodOp_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst hi; rw [if_pos rfl, if_neg hij]; simp
  · by_cases hj : k = j
    · subst hj; rw [if_neg hi, if_pos rfl]; simp
    · rw [if_neg hi, if_neg hj]

theorem herm_smul_real {n : ℕ} (r : ℝ) {A : QOp n} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_smul, hA]
  congr 1
  exact Complex.conj_ofReal r

theorem herm_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) : (onQubit i P * onQubit j Q).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_mul, onQubit_conjTranspose, onQubit_conjTranspose, hP, hQ,
    onQubit_comm i j hij]

theorem herm_site {n : ℕ} (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian) :
    (onQubit i P).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [onQubit_conjTranspose, hP]

theorem pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
theorem pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
theorem pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem herm_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QOp n)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f Matrix.IsHermitian (fun _ _ ha hb => ha.add hb)
    Matrix.isHermitian_zero hf

theorem ham_herm {n : ℕ} (D : HeisData n) : D.ham.IsHermitian := by
  rw [ham_decomp]
  apply Matrix.IsHermitian.add
  · apply herm_sum
    intro p hp
    have hp' : p.1 < p.2 ∧ D.G.Adj p.1 p.2 := by
      classical
      simpa [HeisData.edges] using hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp'.1
    apply Matrix.IsHermitian.neg
    unfold HeisData.bondTerm
    refine ((((Matrix.IsHermitian.add ?_ ?_).add ?_).add ?_).add ?_) <;> apply herm_smul_real <;>
      apply herm_pair _ _ hne <;>
      first | exact pauliX_herm | exact pauliY_herm | exact pauliZ_herm
  · apply herm_sum
    intro i _
    refine (Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_) <;> apply herm_smul_real <;>
      apply herm_site <;>
      first | exact pauliX_herm | exact pauliY_herm | exact pauliZ_herm

theorem trace_exp_ne_zero {n : ℕ} (H : QOp n) (hH : H.IsHermitian) (β : ℝ) :
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • H)) ≠ 0 := by
  set X := -(β : ℂ) • H with hXdef
  have hX : X.IsHermitian := by
    have : X = ((-β : ℝ) : ℂ) • H := by rw [hXdef]; push_cast; rfl
    rw [this]; exact herm_smul_real _ hH
  set Y : QOp n := ((1 / 2 : ℝ) : ℂ) • X with hYdef
  have hY : Y.IsHermitian := herm_smul_real _ hX
  have hYY : Y + Y = X := by
    rw [hYdef, ← add_smul]
    norm_num
  have hK : (NormedSpace.exp X).PosDef := by
    have h1 := (Matrix.PosDef.one (n := Fin n → Fin 2) (R := ℂ)).conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit (Matrix.isUnit_exp Y))
    rw [hY.exp.eq, Matrix.mul_one, ← Matrix.exp_add_of_commute Y Y (Commute.refl Y), hYY] at h1
    exact h1
  exact hK.trace_pos.ne'

end W18

open SFHeisGap W18 in
/-- **Fact 3 (Gibbs states)** (arXiv:2607.14401v1, Fact 3, p. 4). -/
theorem solution {n : ℕ} (D : HeisData n) (hD : D.IsSF) (β : ℝ) (hβ : 0 ≤ β) :
    IsLY 1 (flatten (gibbs β D.ham)) := by
  unfold gibbs
  exact ly_smul _ (inv_ne_zero (trace_exp_ne_zero _ (ham_herm D) β)) _ (goodGen_ham D hD β hβ)
