-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pruning_energy_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:00:09.74642+00:00
-- url     : https://prove2.me/submissions/5eb10092-856b-464d-bb43-eb8e85c19bbc

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma braket_eq (a b : ι → ℂ) : braket a b = star a ⬝ᵥ b := rfl
lemma ip_eq_inner (a b : ι → ℂ) :
    star a ⬝ᵥ b = inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
lemma normSq2_eq_norm (v : ι → ℂ) :
    normSq2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [normSq2, Complex.normSq_eq_norm_sq]
lemma normSq2_nonneg (v : ι → ℂ) : 0 ≤ normSq2 v := by
  rw [normSq2_eq_norm]; positivity
lemma ip_self (v : ι → ℂ) : star v ⬝ᵥ v = (normSq2 v : ℂ) := by
  rw [ip_eq_inner, inner_self_eq_norm_sq_to_K, normSq2_eq_norm]; push_cast; rfl
lemma norm_mulVec_le (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤ ‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
lemma norm_ip_le (a b : ι → ℂ) :
    ‖star a ⬝ᵥ b‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖ := by
  rw [ip_eq_inner]; exact norm_inner_le_norm _ _
lemma norm_ip_mulVec_le (A : Matrix ι ι ℂ) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤ ‖A‖ * (‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖) := by
  calc ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 (A *ᵥ b) : EuclideanSpace ℂ ι)‖ := norm_ip_le _ _
    _ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * (‖A‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖) := by
        gcongr; exact norm_mulVec_le A b
    _ = _ := by ring
lemma re_ip_mulVec_le (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    |(star u ⬝ᵥ (A *ᵥ u)).re| ≤ ‖A‖ * normSq2 u := by
  rw [normSq2_eq_norm, sq]
  exact (Complex.abs_re_le_norm _).trans (norm_ip_mulVec_le A u u)
lemma ip_herm {A : Matrix ι ι ℂ} (hA : Aᴴ = A) (a b : ι → ℂ) :
    star a ⬝ᵥ (A *ᵥ b) = star (A *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, star_mulVec, hA]
lemma star_ip (a b : ι → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  rw [star_dotProduct, star_star, dotProduct_comm]
lemma trace_eq_rank_of_idem (P : Matrix ι ι ℂ) (h : P * P = P) : P.trace = (P.rank : ℂ) := by
  have hi : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  rfl
lemma psd_cs {N : Matrix ι ι ℂ} (hN : N.PosSemidef) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (N *ᵥ b)‖ ^ 2 ≤ (star a ⬝ᵥ (N *ᵥ a)).re * (star b ⬝ᵥ (N *ᵥ b)).re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  have key : ∀ x y : ι → ℂ, star x ⬝ᵥ ((star B * B) *ᵥ y) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
    intro x y
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  rw [key, key, key, ip_self, ip_self]
  simp only [Complex.ofReal_re]
  have := norm_ip_le (B *ᵥ a) (B *ᵥ b)
  rw [normSq2_eq_norm, normSq2_eq_norm]
  calc ‖star (B *ᵥ a) ⬝ᵥ (B *ᵥ b)‖ ^ 2 ≤ (‖(WithLp.toLp 2 (B *ᵥ a) : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 (B *ᵥ b) : EuclideanSpace ℂ ι)‖) ^ 2 := by
        gcongr
    _ = _ := by ring
lemma psd_rayleigh_le_trace {N : Matrix ι ι ℂ} (hN : N.PosSemidef) (v : ι → ℂ) :
    (star v ⬝ᵥ (N *ᵥ v)).re ≤ N.trace.re * normSq2 v := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  have key : star v ⬝ᵥ ((star B * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  rw [key, ip_self]
  simp only [Complex.ofReal_re]
  have htr : (star B * B).trace.re = ∑ i, ∑ j, Complex.normSq (B i j) := by
    rw [Matrix.trace, Finset.sum_comm]
    simp only [diag, mul_apply, star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp
  rw [htr, normSq2, normSq2, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := norm_ip_le (fun j => star (B i j)) v
  have h1 : (B *ᵥ v) i = star (fun j => star (B i j)) ⬝ᵥ v := by
    simp [mulVec, dotProduct]
  rw [h1, Complex.normSq_eq_norm_sq]
  calc ‖star (fun j => star (B i j)) ⬝ᵥ v‖ ^ 2 ≤ (‖(WithLp.toLp 2 (fun j => star (B i j)) : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖) ^ 2 := by gcongr
    _ = normSq2 (fun j => star (B i j)) * normSq2 v := by rw [normSq2_eq_norm, normSq2_eq_norm]; ring
    _ = _ := by simp [normSq2]
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma vmv_mulVec (a b x : ι → ℂ) : vecMulVec a (star b) *ᵥ x = (star b ⬝ᵥ x) • a := by
  ext i; simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]
lemma ip_smul_left (c : ℂ) (a b : ι → ℂ) : star (c • a) ⬝ᵥ b = star c * (star a ⬝ᵥ b) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]
lemma ip_smul_right (c : ℂ) (a b : ι → ℂ) : star a ⬝ᵥ (c • b) = c * (star a ⬝ᵥ b) := by
  rw [dotProduct_smul, smul_eq_mul]
lemma normSq2_smul (c : ℂ) (u : ι → ℂ) : normSq2 (c • u) = Complex.normSq c * normSq2 u := by
  simp [normSq2, Complex.normSq_mul, Finset.mul_sum]
lemma rayleigh_smul (S : Matrix ι ι ℂ) (c : ℂ) (u : ι → ℂ) :
    (star (c • u) ⬝ᵥ (S *ᵥ (c • u))).re = Complex.normSq c * (star u ⬝ᵥ (S *ᵥ u)).re := by
  rw [mulVec_smul, ip_smul_left, ip_smul_right, ← mul_assoc, Complex.star_def,
    mul_comm ((starRingEnd ℂ) c), Complex.mul_conj]
  simp
lemma normSq2_eq_zero {u : ι → ℂ} (h : normSq2 u = 0) : u = 0 := by
  rw [normSq2_eq_norm] at h
  have : (WithLp.toLp 2 u : EuclideanSpace ℂ ι) = 0 := by
    rw [← norm_eq_zero]; nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℂ ι)]
  simpa using congrArg WithLp.ofLp this
lemma exists_unit {u : ι → ℂ} (hu : u ≠ 0) :
    ∃ c : ℂ, normSq2 (c • u) = 1 ∧ Complex.normSq c * normSq2 u = 1 := by
  have hpos : 0 < normSq2 u := by
    rcases (normSq2_nonneg u).lt_or_eq with h | h
    · exact h
    · exact absurd (normSq2_eq_zero h.symm) hu
  have h2 : Complex.normSq (((Real.sqrt (normSq2 u))⁻¹ : ℝ) : ℂ) * normSq2 u = 1 := by
    rw [Complex.normSq_ofReal]
    have hs : Real.sqrt (normSq2 u) ^ 2 = normSq2 u := Real.sq_sqrt hpos.le
    have hs0 : 0 < Real.sqrt (normSq2 u) := Real.sqrt_pos.mpr hpos
    field_simp
    nlinarith
  exact ⟨((Real.sqrt (normSq2 u))⁻¹ : ℝ), by rw [normSq2_smul]; exact h2, h2⟩
lemma mulVec_eq_of_mul_comm {A B : Matrix ι ι ℂ} (h : A * B = B * A) (x : ι → ℂ) :
    A *ᵥ (B *ᵥ x) = B *ᵥ (A *ᵥ x) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
lemma psd_of_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM (fun x => ?_)
  have him := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.nonneg_iff]
  exact ⟨h x, by simpa using him.symm⟩
lemma trace_re_nonneg_of_psd {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  have := hM.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1
lemma proj_quad {R : Matrix ι ι ℂ} (hRH : Rᴴ = R) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((R * A * R) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (A *ᵥ (R *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ip_herm hRH]
lemma proj_norm {R : Matrix ι ι ℂ} (hRR : R * R = R) (hRH : Rᴴ = R) (x : ι → ℂ) :
    star x ⬝ᵥ (R *ᵥ x) = (normSq2 (R *ᵥ x) : ℂ) := by
  rw [← ip_self]
  have : R *ᵥ x = R *ᵥ (R *ᵥ x) := by rw [mulVec_mulVec, hRR]
  conv_lhs => rw [this]
  rw [ip_herm hRH]
lemma topk_ker_unit {S P ν ξ : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℝ} {k : ℕ}
    (hS : S = (lam : ℂ) • vecMulVec v (star v) + ν + ξ) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hk : 1 ≤ k) (hP : IsTopKProj S P k) (w : ι → ℂ) (hw : P *ᵥ w = 0) (hw1 : normSq2 w = 1) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ ν.trace.re / k + ‖ξ‖ := by
  obtain ⟨⟨hPP, hPH⟩, hrank, hcomm, htop⟩ := hP
  simp only [braket_eq] at htop
  have hSH : Sᴴ = S := by
    rw [hS]
    have h1 : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
      ext i j; simp [vecMulVec, mul_comm]
    simp [conjTranspose_add, conjTranspose_smul, h1, hν.isHermitian.eq, hξ.eq]
  set r := (star w ⬝ᵥ (S *ᵥ w)).re with hr
  have hge : ∀ u, P *ᵥ u = u → r * normSq2 u ≤ (star u ⬝ᵥ (S *ᵥ u)).re := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [normSq2]
    obtain ⟨c, hc1, hc2⟩ := exists_unit hu0
    have hPc : P *ᵥ (c • u) = c • u := by rw [mulVec_smul, hu]
    have := htop (c • u) w hPc hw hc1 hw1
    rw [rayleigh_smul] at this
    have hpos : 0 < normSq2 u := by
      rcases (normSq2_nonneg u).lt_or_eq with h | h
      · exact h
      · exact absurd (normSq2_eq_zero h.symm) hu0
    have hcpos : 0 < Complex.normSq c := by
      by_contra hcn; push Not at hcn
      have : Complex.normSq c = 0 := le_antisymm hcn (Complex.normSq_nonneg c)
      rw [this] at hc2; simp at hc2
    calc r * normSq2 u ≤ Complex.normSq c * (star u ⬝ᵥ (S *ᵥ u)).re * normSq2 u :=
          mul_le_mul_of_nonneg_right (hr ▸ this) hpos.le
      _ = (star u ⬝ᵥ (S *ᵥ u)).re * (Complex.normSq c * normSq2 u) := by ring
      _ = _ := by rw [hc2, mul_one]
  set W := vecMulVec w (star w) with hW
  have hWx : ∀ x, W *ᵥ x = (star w ⬝ᵥ x) • w := fun x => vmv_mulVec w w x
  have hww : star w ⬝ᵥ w = 1 := by rw [ip_self, hw1]; simp
  have hPw' : star w ᵥ* P = 0 := by
    have : star (Pᴴ *ᵥ w) = star w ᵥ* P := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [← this, hPH, hw]; simp
  have hPW : P * W = 0 := by rw [hW, mul_vecMulVec, hw]; ext i j; simp [vecMulVec]
  have hWP : W * P = 0 := by rw [hW, vecMulVec_mul, hPw']; ext i j; simp [vecMulVec]
  have hWW : W * W = W := by rw [hW, vecMulVec_mul_vecMulVec, hww, one_smul]
  have hWH : Wᴴ = W := by ext i j; simp [hW, vecMulVec, mul_comm]
  set R1 := P + W with hR1
  have hR1R1 : R1 * R1 = R1 := by
    rw [hR1, add_mul, mul_add, mul_add, hPP, hPW, hWP, hWW]; abel
  have hR1H : R1ᴴ = R1 := by rw [hR1, conjTranspose_add, hPH, hWH]
  have hge1 : ∀ z, R1 *ᵥ z = z → r * normSq2 z ≤ (star z ⬝ᵥ (S *ᵥ z)).re := by
    intro z hz
    set p := P *ᵥ z with hp
    set c := star w ⬝ᵥ z with hc
    have hzdec : z = p + c • w := by
      conv_lhs => rw [← hz]
      rw [hR1, add_mulVec, hWx]
    have hPp : P *ᵥ p = p := by rw [hp, mulVec_mulVec, hPP]
    have hpw : star p ⬝ᵥ w = 0 := by
      rw [hp, ← ip_herm hPH, hw]; simp
    have hwp : star w ⬝ᵥ p = 0 := by rw [← star_ip, hpw]; simp
    have hpSw : star p ⬝ᵥ (S *ᵥ w) = 0 := by
      rw [hp, ← ip_herm hPH, mulVec_eq_of_mul_comm hcomm, hw]; simp
    have hwSp : star w ⬝ᵥ (S *ᵥ p) = 0 := by
      rw [ip_herm hSH, ← star_ip, hpSw]; simp
    have hn : normSq2 z = normSq2 p + Complex.normSq c := by
      have h1 : (normSq2 z : ℂ) = normSq2 p + Complex.normSq c := by
        rw [← ip_self, ← ip_self, hzdec, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, hpw, hwp, hww]
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; push_cast; ring
      exact_mod_cast h1
    have hR : (star z ⬝ᵥ (S *ᵥ z)).re = (star p ⬝ᵥ (S *ᵥ p)).re + Complex.normSq c * r := by
      have h1 : star z ⬝ᵥ (S *ᵥ z) = star p ⬝ᵥ (S *ᵥ p) + (star c * c) * (star w ⬝ᵥ (S *ᵥ w)) := by
        rw [hzdec, mulVec_add, mulVec_smul, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, hpSw, hwSp]
        ring
      rw [h1, Complex.add_re, Complex.star_def, mul_comm ((starRingEnd ℂ) c), Complex.mul_conj, hr]
      simp
    rw [hR, hn]
    have := hge p hPp
    nlinarith [Complex.normSq_nonneg c]
  set y := R1 *ᵥ v with hy
  have hR1y : R1 *ᵥ y = y := by rw [hy, mulVec_mulVec, hR1R1]
  have hR1w : R1 *ᵥ w = w := by rw [hR1, add_mulVec, hw, hWx, hww]; simp
  obtain ⟨e, he1, hR1e, hev⟩ : ∃ e : ι → ℂ, star e ⬝ᵥ e = 1 ∧ R1 *ᵥ e = e ∧ y = (star e ⬝ᵥ v) • e := by
    by_cases hy0 : y = 0
    · refine ⟨w, hww, hR1w, ?_⟩
      have : star w ⬝ᵥ v = 0 := by
        have h' : star w ⬝ᵥ v = star w ⬝ᵥ y := by rw [hy, ip_herm hR1H, hR1w]
        rw [h', hy0]; simp
      rw [this, hy0, zero_smul]
    · obtain ⟨c, hc1, hc2⟩ := exists_unit hy0
      refine ⟨c • y, by rw [ip_self, hc1]; simp, by rw [mulVec_smul, hR1y], ?_⟩
      have hev : star (c • y) ⬝ᵥ v = star c * (normSq2 y : ℂ) := by
        have h1 : star y ⬝ᵥ (R1 *ᵥ v) = star y ⬝ᵥ v := by rw [ip_herm hR1H, hR1y]
        rw [ip_smul_left, ← h1, ← hy, ip_self]
      rw [hev, smul_smul]
      have : star c * (normSq2 y : ℂ) * c = 1 := by
        rw [mul_comm, ← mul_assoc, Complex.star_def, Complex.mul_conj]
        exact_mod_cast hc2
      rw [this, one_smul]
  set E := vecMulVec e (star e) with hE
  have hEx : ∀ x, E *ᵥ x = (star e ⬝ᵥ x) • e := fun x => vmv_mulVec e e x
  have hee' : star e ᵥ* R1 = star e := by
    have : star (R1ᴴ *ᵥ e) = star e ᵥ* R1 := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [← this, hR1H, hR1e]
  have hR1E : R1 * E = E := by rw [hE, mul_vecMulVec, hR1e]
  have hER1 : E * R1 = E := by rw [hE, vecMulVec_mul, hee']
  have hEE : E * E = E := by rw [hE, vecMulVec_mul_vecMulVec, he1, one_smul]
  have hEH : Eᴴ = E := by ext i j; simp [hE, vecMulVec, mul_comm]
  set R' := R1 - E with hR'
  have hR'R' : R' * R' = R' := by
    rw [hR', sub_mul, mul_sub, mul_sub, hR1R1, hR1E, hER1, hEE]; abel
  have hR'H : R'ᴴ = R' := by rw [hR', conjTranspose_sub, hR1H, hEH]
  have hR1R' : R1 * R' = R' := by rw [hR', mul_sub, hR1R1, hR1E]
  have hR'v : R' *ᵥ v = 0 := by rw [hR', sub_mulVec, ← hy, hEx, ← hev, sub_self]
  have htrP : P.trace = (k : ℂ) := by rw [trace_eq_rank_of_idem P hPP, hrank]
  have htrR' : R'.trace = (k : ℂ) := by
    rw [hR', trace_sub, hR1, trace_add, htrP, hW, hE, trace_vecMulVec, trace_vecMulVec,
      dotProduct_comm, hww, dotProduct_comm, he1]; ring
  have hRSR : ((R' * S * R').trace).re ≥ r * k := by
    set M := R' * S * R' - (r : ℂ) • R' with hM
    have hMH : M.IsHermitian := by
      unfold IsHermitian
      rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hR'H, hSH]
      simp [mul_assoc]
    have hMpsd : M.PosSemidef := by
      refine psd_of_re hMH (fun x => ?_)
      have hq : star x ⬝ᵥ (M *ᵥ x) = star (R' *ᵥ x) ⬝ᵥ (S *ᵥ (R' *ᵥ x)) - (r : ℂ) * (normSq2 (R' *ᵥ x) : ℂ) := by
        rw [hM, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          proj_quad hR'H, proj_norm hR'R' hR'H]
      rw [hq, Complex.sub_re]
      have hz : R1 *ᵥ (R' *ᵥ x) = R' *ᵥ x := by rw [mulVec_mulVec, hR1R']
      have := hge1 _ hz
      have h2 : ((r : ℂ) * (normSq2 (R' *ᵥ x) : ℂ)).re = r * normSq2 (R' *ᵥ x) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2]; linarith
    have := trace_re_nonneg_of_psd hMpsd
    rw [hM, trace_sub, trace_smul, htrR', Complex.sub_re] at this
    simp at this
    linarith
  have hcyc : (R' * S * R').trace = (R' * S).trace := by
    rw [trace_mul_cycle, hR'R']
  have hRv0 : (R' * vecMulVec v (star v)).trace = 0 := by
    rw [mul_vecMulVec, hR'v, trace_vecMulVec]; simp
  have hνbd : ((R' * ν).trace).re ≤ ν.trace.re := by
    have hpsd := hν.conjTranspose_mul_mul_same (1 - R')
    have h0 := trace_re_nonneg_of_psd hpsd
    have heq : ((1 - R')ᴴ * ν * (1 - R')).trace = ν.trace - (R' * ν).trace := by
      rw [trace_mul_cycle, conjTranspose_sub, conjTranspose_one, hR'H]
      have : (1 - R') * (1 - R') = 1 - R' := IsIdempotentElem.one_sub hR'R'
      rw [this, sub_mul, one_mul, trace_sub]
    rw [heq, Complex.sub_re] at h0
    linarith
  have hξbd : ((R' * ξ).trace).re ≤ ‖ξ‖ * k := by
    set M := (‖ξ‖ : ℂ) • R' - R' * ξ * R' with hM
    have hMH : M.IsHermitian := by
      unfold IsHermitian
      rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hR'H, hξ.eq]
      simp [mul_assoc]
    have hMpsd : M.PosSemidef := by
      refine psd_of_re hMH (fun x => ?_)
      have hq : star x ⬝ᵥ (M *ᵥ x) = (‖ξ‖ : ℂ) * (normSq2 (R' *ᵥ x) : ℂ) - star (R' *ᵥ x) ⬝ᵥ (ξ *ᵥ (R' *ᵥ x)) := by
        rw [hM, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          proj_quad hR'H, proj_norm hR'R' hR'H]
      rw [hq, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      have := re_ip_mulVec_le ξ (R' *ᵥ x)
      have := le_abs_self (star (R' *ᵥ x) ⬝ᵥ (ξ *ᵥ (R' *ᵥ x))).re
      linarith
    have h0 := trace_re_nonneg_of_psd hMpsd
    have hc : (R' * ξ * R').trace = (R' * ξ).trace := by rw [trace_mul_cycle, hR'R']
    rw [hM, trace_sub, trace_smul, htrR', hc, Complex.sub_re] at h0
    simp at h0
    linarith
  have htot : ((R' * S * R').trace).re ≤ ν.trace.re + ‖ξ‖ * k := by
    rw [hcyc, hS, mul_add, mul_add, mul_smul_comm, trace_add, trace_add, trace_smul, hRv0]
    simp only [smul_zero, zero_add, Complex.add_re]
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_add' _ _ _ hkpos.ne', le_div_iff₀ hkpos]
  linarith
lemma normSq2_pos {u : ι → ℂ} (hu : u ≠ 0) : 0 < normSq2 u := by
  rcases (normSq2_nonneg u).lt_or_eq with h | h
  · exact h
  · exact absurd (normSq2_eq_zero h.symm) hu
lemma topk_ker {S P ν ξ : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℝ} {k : ℕ}
    (hS : S = (lam : ℂ) • vecMulVec v (star v) + ν + ξ) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hk : 1 ≤ k) (hP : IsTopKProj S P k) (w : ι → ℂ) (hw : P *ᵥ w = 0) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ (ν.trace.re / k + ‖ξ‖) * normSq2 w := by
  by_cases hw0 : w = 0
  · subst hw0; simp [normSq2]
  obtain ⟨c, hc1, hc2⟩ := exists_unit hw0
  have hPc : P *ᵥ (c • w) = 0 := by rw [mulVec_smul, hw, smul_zero]
  have h := topk_ker_unit hS hν hξ hk hP (c • w) hPc hc1
  rw [rayleigh_smul] at h
  have hcpos : 0 < Complex.normSq c := by
    by_contra hcn; push Not at hcn
    have : Complex.normSq c = 0 := le_antisymm hcn (Complex.normSq_nonneg c)
    rw [this] at hc2; simp at hc2
  have hpos := normSq2_pos hw0
  have e : (star w ⬝ᵥ (S *ᵥ w)).re = (Complex.normSq c * (star w ⬝ᵥ (S *ᵥ w)).re) * normSq2 w := by
    have : Complex.normSq c * (star w ⬝ᵥ (S *ᵥ w)).re * normSq2 w
        = (star w ⬝ᵥ (S *ᵥ w)).re * (Complex.normSq c * normSq2 w) := by ring
    rw [this, hc2, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h hpos.le
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma rayleigh_diag (d : ι → ℝ) (z : ι → ℂ) (m : ℝ) (hm : ∀ i, d i ≤ m) :
    (star z ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ z)).re ≤ m * normSq2 z := by
  simp only [mulVec_diagonal, dotProduct, Complex.re_sum, normSq2, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have : (star z i * ((d i : ℂ) * z i)).re = d i * Complex.normSq (z i) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (hm i) (Complex.normSq_nonneg _)
lemma herm_top [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ (a : ℝ) (φ : ι → ℂ), normSq2 φ = 1 ∧ A *ᵥ φ = (a : ℂ) • φ ∧
      ∀ y, (star y ⬝ᵥ (A *ᵥ y)).re ≤ a * normSq2 y := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  refine ⟨hA.eigenvalues i0, ⇑(hA.eigenvectorBasis i0), ?_, ?_, ?_⟩
  · rw [normSq2_eq_norm]
    simp [(hA.eigenvectorBasis).orthonormal.1 i0]
  · rw [hA.mulVec_eigenvectorBasis i0]
    ext j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  · intro y
    set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
    have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
      conv_lhs => rw [hA.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]; rfl
    set z := star U *ᵥ y with hz
    have hyz : y = U *ᵥ z := by rw [hz, mulVec_mulVec, hUU', one_mulVec]
    have e1 : star y ⬝ᵥ (A *ᵥ y) = star z ⬝ᵥ (diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z) := by
      conv_lhs => rw [hspec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hz, dotProduct_mulVec, star_mulVec,
        star_eq_conjTranspose, conjTranspose_conjTranspose]
    have e2 : normSq2 z = normSq2 y := by
      have h : (normSq2 z : ℂ) = normSq2 y := by
        rw [← ip_self, ← ip_self, hz, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose,
          conjTranspose_conjTranspose, vecMul_vecMul, ← star_eq_conjTranspose, hUU', vecMul_one]
      exact_mod_cast h
    rw [e1, ← e2]
    exact rayleigh_diag _ z _ (fun i => hi0 i (Finset.mem_univ i))
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma conj_mul_eq (c : ℂ) : star c * c = (Complex.normSq c : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
lemma pyth (a b : ι → ℂ) (h : star a ⬝ᵥ b = 0) : normSq2 (a + b) = normSq2 a + normSq2 b := by
  have h' : star b ⬝ᵥ a = 0 := by rw [← star_ip, h, star_zero]
  have : (normSq2 (a + b) : ℂ) = normSq2 a + normSq2 b := by
    rw [← ip_self, ← ip_self, ← ip_self, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      h, h']; ring
  exact_mod_cast this
lemma off_norm (e y : ι → ℂ) (he : star e ⬝ᵥ e = 1) :
    normSq2 (y - (star e ⬝ᵥ y) • e) = normSq2 y - Complex.normSq (star e ⬝ᵥ y) := by
  set c := star e ⬝ᵥ y with hc
  have hye : star y ⬝ᵥ e = star c := by rw [hc, star_ip]
  have : (normSq2 (y - c • e) : ℂ) = normSq2 y - Complex.normSq c := by
    rw [← ip_self, ← ip_self, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, he, hye, ← hc,
      Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    ring
  exact_mod_cast this
lemma off_orth (e y : ι → ℂ) (he : star e ⬝ᵥ e = 1) :
    star e ⬝ᵥ (y - (star e ⬝ᵥ y) • e) = 0 := by
  rw [dotProduct_sub, ip_smul_right, he, mul_one, sub_self]
lemma normSq_ip_comm (a b : ι → ℂ) : Complex.normSq (star a ⬝ᵥ b) = Complex.normSq (star b ⬝ᵥ a) := by
  rw [← star_ip, Complex.star_def, Complex.normSq_conj]
lemma par_le (p q : ι → ℂ) : normSq2 (p + q) ≤ 2 * normSq2 p + 2 * normSq2 q := by
  rw [normSq2_eq_norm, normSq2_eq_norm, normSq2_eq_norm]
  have h := norm_add_le (WithLp.toLp 2 p : EuclideanSpace ℂ ι) (WithLp.toLp 2 q)
  have e : (WithLp.toLp 2 (p + q) : EuclideanSpace ℂ ι) = WithLp.toLp 2 p + WithLp.toLp 2 q := rfl
  rw [e]
  have h0 := norm_nonneg (WithLp.toLp 2 p + WithLp.toLp 2 q : EuclideanSpace ℂ ι)
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 p : EuclideanSpace ℂ ι)‖ - ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖)]
lemma angle_le (ψ φ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : normSq2 φ = 1) (γ : ℂ) :
    1 - Complex.normSq (star φ ⬝ᵥ ψ) ≤ normSq2 (φ - γ • ψ) := by
  set X := star ψ ⬝ᵥ φ with hX
  have e : φ - γ • ψ = (φ - X • ψ) + (X - γ) • ψ := by
    rw [sub_smul]; abel
  have hor : star (φ - X • ψ) ⬝ᵥ ((X - γ) • ψ) = 0 := by
    rw [ip_smul_right, ← star_ip, off_orth ψ φ hψ, star_zero, mul_zero]
  rw [e, pyth _ _ hor, off_norm ψ φ hψ, hφ, normSq2_smul, ← hX, normSq_ip_comm φ ψ, ← hX]
  have h1 : normSq2 ψ = 1 := by
    have : (normSq2 ψ : ℂ) = 1 := by rw [← ip_self, hψ]
    exact_mod_cast this
  rw [h1]
  nlinarith [Complex.normSq_nonneg (X - γ)]
lemma nu_bound {ν : Matrix ι ι ℂ} (hν : ν.PosSemidef) (ψ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hνψ : ν *ᵥ ψ = 0) (y : ι → ℂ) :
    (star y ⬝ᵥ (ν *ᵥ y)).re ≤ ‖ν‖ * (normSq2 y - Complex.normSq (star ψ ⬝ᵥ y)) := by
  set c := star ψ ⬝ᵥ y with hc
  set y' := y - c • ψ with hy'
  have h1 : ν *ᵥ y' = ν *ᵥ y := by rw [hy', mulVec_sub, mulVec_smul, hνψ, smul_zero, sub_zero]
  have h2 : star ψ ⬝ᵥ (ν *ᵥ y) = 0 := by
    rw [ip_herm hν.isHermitian.eq, hνψ]; simp
  have h3 : star y' ⬝ᵥ (ν *ᵥ y') = star y ⬝ᵥ (ν *ᵥ y) := by
    rw [h1, hy', star_sub, sub_dotProduct, ip_smul_left, h2, mul_zero, sub_zero]
  have := re_ip_mulVec_le ν y'
  rw [h3, hy', off_norm ψ y hψ] at this
  exact le_trans (le_abs_self _) this
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma qnu_bound (v : ι → ℂ) (lam t : ℝ) (ν ξ P : Matrix ι ι ℂ) (k : ℕ)
    (hlam : 0 < lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian) (hk : 1 ≤ k)
    (hP : IsTopKProj ((lam : ℂ) • vecMulVec v (star v) + ν + ξ) P k) (ht : ν.trace.re ≤ t)
    (y : ι → ℂ) :
    normSq2 ((1 - P) *ᵥ (ν *ᵥ y)) ≤ t * (t / k + 2 * ‖ξ‖) * normSq2 y := by
  set S := (lam : ℂ) • vecMulVec v (star v) + ν + ξ with hS
  have hP' := hP
  obtain ⟨⟨hPP, hPH⟩, -, -, -⟩ := hP'
  set Q := 1 - P with hQ
  have hQQ : Q * Q = Q := IsIdempotentElem.one_sub hPP
  have hQH : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPH]
  set z := Q *ᵥ (ν *ᵥ y) with hz
  have hPz : P *ᵥ z = 0 := by
    rw [hz, mulVec_mulVec, hQ, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  set g := ‖ξ‖ with hg
  set T0 := ν.trace.re with hT0
  have hg0 : 0 ≤ g := norm_nonneg _
  have hT00 : 0 ≤ T0 := trace_re_nonneg_of_psd hν
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set c := T0 / k + 2 * g with hc
  have hF := topk_ker hS hν hξ hk hP z hPz
  have hSz : (star z ⬝ᵥ (S *ᵥ z)).re = lam * Complex.normSq (star v ⬝ᵥ z)
      + (star z ⬝ᵥ (ν *ᵥ z)).re + (star z ⬝ᵥ (ξ *ᵥ z)).re := by
    have e : star z ⬝ᵥ (S *ᵥ z) = (lam : ℂ) * (Complex.normSq (star v ⬝ᵥ z) : ℂ)
        + star z ⬝ᵥ (ν *ᵥ z) + star z ⬝ᵥ (ξ *ᵥ z) := by
      rw [hS, add_mulVec, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_add,
        dotProduct_smul, ip_smul_right, smul_eq_mul, ← conj_mul_eq, ← star_ip v z]
      ring
    rw [e, Complex.add_re, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnz : (star z ⬝ᵥ (ν *ᵥ z)).re ≤ c * normSq2 z := by
    have h1 := neg_le_of_abs_le (re_ip_mulVec_le ξ z)
    have h2 : 0 ≤ lam * Complex.normSq (star v ⬝ᵥ z) :=
      mul_nonneg hlam.le (Complex.normSq_nonneg _)
    rw [hSz] at hF
    rw [hc]; nlinarith
  have hzz : star z ⬝ᵥ (ν *ᵥ y) = (normSq2 z : ℂ) := by
    have hQz : Q *ᵥ z = z := by rw [hz, mulVec_mulVec, hQQ]
    rw [← ip_self]
    conv_rhs => rw [hz]
    rw [ip_herm hQH, hQz]
  have hcs := psd_cs hν z y
  rw [hzz, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hcs
  have hy := psd_rayleigh_le_trace hν y
  have hyy0 : 0 ≤ (star y ⬝ᵥ (ν *ᵥ y)).re :=
    (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg y)).1
  have hzn0 : 0 ≤ (star z ⬝ᵥ (ν *ᵥ z)).re :=
    (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg z)).1
  set X := normSq2 z with hX
  have hX0 : 0 ≤ X := normSq2_nonneg _
  have hY0 : 0 ≤ normSq2 y := normSq2_nonneg _
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have key : X ^ 2 ≤ (c * X) * (T0 * normSq2 y) :=
    le_trans hcs (mul_le_mul hnz hy hyy0 (by positivity))
  have hcT : c ≤ t / k + 2 * g := by
    rw [hc]; have := div_le_div_of_nonneg_right ht hkpos.le; linarith
  rcases hX0.lt_or_eq with hXp | hXz
  · have h1 : X ≤ c * T0 * normSq2 y := by nlinarith
    calc X ≤ c * T0 * normSq2 y := h1
      _ ≤ (t / k + 2 * g) * t * normSq2 y := by
          apply mul_le_mul_of_nonneg_right _ hY0
          exact mul_le_mul hcT ht hT00 (by linarith)
      _ = _ := by ring
  · rw [← hXz]
    have : 0 ≤ t := le_trans hT00 ht
    have : 0 ≤ t / k + 2 * g := by positivity
    positivity
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma real_e4 (lam V x T0 t k g p q A : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hV : 0 ≤ V) (hg : 0 ≤ g)
    (hT : T0 ≤ t) (hA : 0 ≤ A) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (H : lam * V * x ≤ (T0 / k + g) * x + p + q)
    (hp : p ≤ Real.sqrt x * (A * Real.sqrt V)) (hq : q ≤ g * (Real.sqrt x * Real.sqrt V))
    (hxV : x ≤ V) :
    (lam * V - t / k) * Real.sqrt x ≤ (A + 2 * g) * Real.sqrt V := by
  set r := Real.sqrt x with hr
  set s := Real.sqrt V with hs
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hrr : r * r = x := Real.mul_self_sqrt hx
  have hss : s * s = V := Real.mul_self_sqrt hV
  have hrs : r ≤ s := Real.sqrt_le_sqrt hxV
  have hTk : T0 / k ≤ t / k := div_le_div_of_nonneg_right hT hk.le
  have hgx : g * x ≤ g * (r * s) := by
    rw [← hrr]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrs hr0) hg
  rcases hr0.lt_or_eq with hrp | hrz
  · have h1 : (lam * V) * r * r ≤ (T0 / k) * r * r + (A + 2 * g) * s * r := by
      have : (lam * V) * r * r = lam * V * x := by rw [mul_assoc, hrr]
      have h2 : (T0 / k) * r * r = (T0 / k) * x := by rw [mul_assoc, hrr]
      rw [this, h2]; nlinarith
    have h3 : (lam * V) * r ≤ (T0 / k) * r + (A + 2 * g) * s := by
      have : ((lam * V) * r) * r ≤ ((T0 / k) * r + (A + 2 * g) * s) * r := by nlinarith
      exact le_of_mul_le_mul_right this hrp
    nlinarith
  · rw [← hrz, mul_zero]; positivity
lemma eq4_core (v : ι → ℂ) (lam t : ℝ) (ν ξ P : Matrix ι ι ℂ) (k : ℕ)
    (hlam : 0 < lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian) (hk : 1 ≤ k)
    (hP : IsTopKProj ((lam : ℂ) • vecMulVec v (star v) + ν + ξ) P k) (ht : ν.trace.re ≤ t) :
    (lam * normSq2 v - t / k) * Real.sqrt (normSq2 ((1 - P) *ᵥ v)) ≤
      (Real.sqrt (t ^ 2 / k + 2 * t * ‖ξ‖) + 2 * ‖ξ‖) * Real.sqrt (normSq2 v) := by
  set S := (lam : ℂ) • vecMulVec v (star v) + ν + ξ with hS
  have hP' := hP
  obtain ⟨⟨hPP, hPH⟩, -, hcomm, -⟩ := hP'
  set Q := 1 - P with hQ
  have hQQ : Q * Q = Q := IsIdempotentElem.one_sub hPP
  have hQH : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPH]
  set w := Q *ᵥ v with hw
  have hPw : P *ᵥ w = 0 := by
    rw [hw, mulVec_mulVec, hQ, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  set x := normSq2 w with hx
  set V := normSq2 v with hV
  set T0 := ν.trace.re with hT0
  set g := ‖ξ‖ with hg
  have hvw : star v ⬝ᵥ w = (x : ℂ) := by rw [hw, proj_norm hQQ hQH]
  have hwv : star w ⬝ᵥ v = (x : ℂ) := by
    rw [← star_ip, hvw]; simp
  have hF := topk_ker hS hν hξ hk hP w hPw
  have hSw : star w ⬝ᵥ (S *ᵥ w) = (lam : ℂ) * ((x : ℂ) * (x : ℂ)) + star w ⬝ᵥ (ν *ᵥ w)
      + star w ⬝ᵥ (ξ *ᵥ w) := by
    rw [hS, add_mulVec, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvw, hwv]
  have hSv' : star w ⬝ᵥ (S *ᵥ v) = star w ⬝ᵥ (S *ᵥ w) := by
    have hv' : v = w + P *ᵥ v := by
      rw [hw, hQ, sub_mulVec, one_mulVec]; abel
    conv_lhs => rw [hv']
    rw [mulVec_add, dotProduct_add, ← mulVec_eq_of_mul_comm hcomm, ip_herm hPH, hPw]
    simp
  have hSv : star w ⬝ᵥ (S *ᵥ v) = (lam : ℂ) * ((V : ℂ) * (x : ℂ)) + star w ⬝ᵥ (ν *ᵥ v)
      + star w ⬝ᵥ (ξ *ᵥ v) := by
    rw [hS, add_mulVec, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwv, ip_self]
  set a := (star w ⬝ᵥ (ν *ᵥ w)).re with ha
  set p := ‖star w ⬝ᵥ (ν *ᵥ v)‖ with hp
  set q := ‖star w ⬝ᵥ (ξ *ᵥ v)‖ with hq
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg w)).1
  have hx0 : 0 ≤ x := normSq2_nonneg w
  have hV0 : 0 ≤ V := normSq2_nonneg v
  have hT00 : 0 ≤ T0 := trace_re_nonneg_of_psd hν
  have hg0 : 0 ≤ g := norm_nonneg _
  have H2 : lam * V * x ≤ (T0 / k + g) * x + p + q := by
    have e := congrArg Complex.re (hSv.symm.trans hSv')
    rw [hSw] at e
    simp only [Complex.add_re] at e
    have e2 : ((lam : ℂ) * ((V : ℂ) * (x : ℂ))).re = lam * V * x := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have e3 : ((lam : ℂ) * ((x : ℂ) * (x : ℂ))).re = lam * x ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [e2, e3] at e
    have i1 := neg_le_of_abs_le (Complex.abs_re_le_norm (star w ⬝ᵥ (ν *ᵥ v)))
    have i2 := neg_le_of_abs_le (Complex.abs_re_le_norm (star w ⬝ᵥ (ξ *ᵥ v)))
    have hFS : (star w ⬝ᵥ (S *ᵥ w)).re = lam * x ^ 2 + a + (star w ⬝ᵥ (ξ *ᵥ w)).re := by
      have := congrArg Complex.re hSw
      simp only [Complex.add_re] at this
      rw [this, e3]
    linarith
  have hnx : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ = Real.sqrt x := by
    rw [hx, normSq2_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  have hnv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = Real.sqrt V := by
    rw [hV, normSq2_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  have hq' : q ≤ g * (Real.sqrt x * Real.sqrt V) := by
    have h1 := norm_ip_mulVec_le ξ w v
    rw [hnx, hnv] at h1; exact h1
  set A := Real.sqrt (t ^ 2 / k + 2 * t * g) with hA
  have hp' : p ≤ Real.sqrt x * (A * Real.sqrt V) := by
    have hwQ : star w ⬝ᵥ (ν *ᵥ v) = star w ⬝ᵥ (Q *ᵥ (ν *ᵥ v)) := by
      have hQw : Q *ᵥ w = w := by rw [hw, mulVec_mulVec, hQQ]
      rw [ip_herm hQH, hQw]
    have h1 := norm_ip_le w (Q *ᵥ (ν *ᵥ v))
    rw [← hwQ, hnx] at h1
    have h2 := qnu_bound v lam t ν ξ P k hlam hν hξ hk hP ht v
    have h3 : ‖(WithLp.toLp 2 (Q *ᵥ (ν *ᵥ v)) : EuclideanSpace ℂ ι)‖ ≤ A * Real.sqrt V := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← normSq2_eq_norm, hA, ← Real.sqrt_mul']
      · apply Real.sqrt_le_sqrt
        have : t ^ 2 / k + 2 * t * g = t * (t / k + 2 * g) := by ring
        rw [this]; exact h2
      · exact hV0
    calc p ≤ Real.sqrt x * ‖(WithLp.toLp 2 (Q *ᵥ (ν *ᵥ v)) : EuclideanSpace ℂ ι)‖ := h1
      _ ≤ Real.sqrt x * (A * Real.sqrt V) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  have H3 : x ≤ V := by
    have e : (V : ℂ) = (x : ℂ) + (normSq2 (P *ᵥ v) : ℂ) := by
      rw [hV, ← ip_self, ← hvw, ← proj_norm hPP hPH, ← dotProduct_add, hw, ← add_mulVec, hQ,
        sub_add_cancel, one_mulVec]
    have e' : V = x + normSq2 (P *ᵥ v) := by exact_mod_cast e
    have := normSq2_nonneg (P *ᵥ v)
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  exact real_e4 lam V x T0 t k g p q A hkpos hx0 hV0 hg0 ht (Real.sqrt_nonneg _) (norm_nonneg _)
    (norm_nonneg _) H2 hp' hq' H3
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma pruning_linear (v : ι → ℂ) (lam t : ℝ) (ν ξ P : Matrix ι ι ℂ) (k : ℕ)
    (hlam : 0 < lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian) (hk : 1 ≤ k)
    (hP : IsTopKProj ((lam : ℂ) • vecMulVec v (star v) + ν + ξ) P k) (ht : ν.trace.re ≤ t) :
    normSq2 ((1 - P) *ᵥ v) ≤ t / (lam * k) + 2 * ‖ξ‖ / lam := by
  set S := (lam : ℂ) • vecMulVec v (star v) + ν + ξ with hS
  have hP' := hP
  obtain ⟨⟨hPP, hPH⟩, -, hcomm, -⟩ := hP'
  set Q := 1 - P with hQ
  have hQQ : Q * Q = Q := IsIdempotentElem.one_sub hPP
  have hQH : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPH]
  set w := Q *ᵥ v with hw
  have hPw : P *ᵥ w = 0 := by
    rw [hw, mulVec_mulVec, hQ, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  set x := normSq2 w with hx
  set T0 := ν.trace.re with hT0
  set g := ‖ξ‖ with hg
  have hvw : star v ⬝ᵥ w = (x : ℂ) := by rw [hw, proj_norm hQQ hQH]
  have hwv : star w ⬝ᵥ v = (x : ℂ) := by
    rw [← star_ip, hvw]; simp
  have hF := topk_ker hS hν hξ hk hP w hPw
  have hSw : star w ⬝ᵥ (S *ᵥ w) = (lam : ℂ) * ((x : ℂ) * (x : ℂ)) + star w ⬝ᵥ (ν *ᵥ w)
      + star w ⬝ᵥ (ξ *ᵥ w) := by
    rw [hS, add_mulVec, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvw, hwv]
  set a := (star w ⬝ᵥ (ν *ᵥ w)).re with ha
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg w)).1
  have hx0 : 0 ≤ x := normSq2_nonneg w
  have hT00 : 0 ≤ T0 := trace_re_nonneg_of_psd hν
  have hg0 : 0 ≤ g := norm_nonneg _
  have H1 : lam * x ^ 2 + a ≤ (T0 / k + 2 * g) * x := by
    have e := congrArg Complex.re hSw
    simp only [Complex.add_re] at e
    have e2 : ((lam : ℂ) * ((x : ℂ) * (x : ℂ))).re = lam * x ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [e2] at e
    have hξw := re_ip_mulVec_le ξ w
    have := neg_abs_le (star w ⬝ᵥ (ξ *ᵥ w)).re
    nlinarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hTk : T0 / k ≤ t / k := div_le_div_of_nonneg_right ht hkpos.le
  have hTk0 : 0 ≤ T0 / k := div_nonneg hT00 hkpos.le
  have hlx : lam * x ≤ t / k + 2 * g := by
    rcases hx0.lt_or_eq with hxp | hxz
    · have : lam * x * x ≤ (T0 / k + 2 * g) * x := by nlinarith
      have := le_of_mul_le_mul_right this hxp
      linarith
    · rw [← hxz, mul_zero]; linarith
  have e : t / (lam * k) + 2 * g / lam = (t / k + 2 * g) / lam := by
    field_simp
  rw [e, le_div_iff₀ hlam]
  linarith
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1000000 in
lemma real_l42 (lam V x t k g A : ℝ) (hlam : 0 < lam) (hk : 1 ≤ k) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hA : A = Real.sqrt (t ^ 2 / k + 2 * t * g))
    (h2 : x ≤ t / (lam * k) + 2 * g / lam)
    (h4 : (lam * V - t / k) * Real.sqrt x ≤ (A + 2 * g) * Real.sqrt V) (hxV : x ≤ V) :
    x ≤ 80 * t / (lam * k) + 160 * k * g ^ 2 / (lam * (lam * V + t)) := by
  have hk0 : 0 < k := by linarith
  set D := lam * V + t with hD
  have hD0 : 0 ≤ D := by positivity
  have hR0 : 0 ≤ 80 * t / (lam * k) + 160 * k * g ^ 2 / (lam * D) := by positivity
  rcases hD0.lt_or_eq with hDp | hDz
  · have hlD : 0 < lam * D := mul_pos hlam hDp
    have goal_equiv : x * (lam * D) ≤ 80 * t * D / k + 160 * k * g ^ 2 →
        x ≤ 80 * t / (lam * k) + 160 * k * g ^ 2 / (lam * D) := by
      intro h
      have e : 80 * t / (lam * k) + 160 * k * g ^ 2 / (lam * D) =
          (80 * t * D / k + 160 * k * g ^ 2) / (lam * D) := by
        field_simp
      rw [e, le_div_iff₀ hlD]; exact h
    apply goal_equiv
    have htk : t / k * k = t := by field_simp
    have htk0 : 0 ≤ t / k := div_nonneg ht hk0.le
    by_cases hcase : lam * V ≤ 2 * t
    · 
      have h2' : x * (lam * k) ≤ t + 2 * g * k := by
        have e : t / (lam * k) + 2 * g / lam = (t + 2 * g * k) / (lam * k) := by field_simp
        rw [e, le_div_iff₀ (by positivity)] at h2; exact h2
      have hD3 : D ≤ 3 * t := by linarith
      have h5 : x * (lam * D) * k ≤ (t + 2 * g * k) * D := by
        have := mul_le_mul_of_nonneg_right h2' hD0
        calc x * (lam * D) * k = x * (lam * k) * D := by ring
          _ ≤ _ := this
      have h6 : (t + 2 * g * k) * D ≤ 80 * t * D + 160 * k ^ 2 * g ^ 2 := by
        have y1 : 2 * g * k * D ≤ 2 * g * k * (3 * t) := by
          have : 0 ≤ 2 * g * k := by positivity
          exact mul_le_mul_of_nonneg_left hD3 this
        have y2 : 6 * (t * (g * k)) ≤ 9 * t ^ 2 + (g * k) ^ 2 := by
          have := sq_nonneg (3 * t - g * k)
          linarith [show (3 * t - g * k) ^ 2 = 9 * t ^ 2 - 6 * (t * (g * k)) + (g * k) ^ 2 by ring]
        have y3 : t ^ 2 ≤ t * D := by
          have hlv := mul_nonneg hlam.le hV
          have : t ≤ D := by rw [hD]; linarith
          rw [sq]; exact mul_le_mul_of_nonneg_left this ht
        have y4 : 0 ≤ t * D := mul_nonneg ht hD0
        have y5 : 0 ≤ k ^ 2 * g ^ 2 := by positivity
        have e1 : (t + 2 * g * k) * D = t * D + 2 * g * k * D := by ring
        have e2 : 2 * g * k * (3 * t) = 6 * (t * (g * k)) := by ring
        have e3 : (g * k) ^ 2 = k ^ 2 * g ^ 2 := by ring
        rw [e1]; rw [e2] at y1; rw [e3] at y2
        linarith
      have h7 : x * (lam * D) * k ≤ (80 * t * D / k + 160 * k * g ^ 2) * k := by
        have e : (80 * t * D / k + 160 * k * g ^ 2) * k = 80 * t * D + 160 * k ^ 2 * g ^ 2 := by
          field_simp
        rw [e]; linarith
      exact le_of_mul_le_mul_right h7 hk0
    · 
      push Not at hcase
      have hVp : 0 < V := by
        by_contra hv; push Not at hv
        have : V = 0 := le_antisymm hv hV
        rw [this] at hcase; linarith
      have hlow : D / 4 ≤ lam * V - t / k := by
        have : t / k ≤ t := div_le_self ht hk
        linarith
      have hA0 : 0 ≤ A := by rw [hA]; exact Real.sqrt_nonneg _
      have hA2 : A ^ 2 = t ^ 2 / k + 2 * t * g := by
        rw [hA, Real.sq_sqrt]; positivity
      have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
      have hsV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV
      have h4' : D / 4 * Real.sqrt x ≤ (A + 2 * g) * Real.sqrt V :=
        le_trans (mul_le_mul_of_nonneg_right hlow (Real.sqrt_nonneg _)) h4
      have hsq : (D / 4 * Real.sqrt x) ^ 2 ≤ ((A + 2 * g) * Real.sqrt V) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4' 2
      rw [mul_pow, mul_pow, hsx, hsV] at hsq
      have hAg : (A + 2 * g) ^ 2 ≤ 2 * A ^ 2 + 8 * g ^ 2 := by
        have := sq_nonneg (A - 2 * g)
        linarith [show (A - 2 * g) ^ 2 = A ^ 2 - 4 * A * g + 4 * g ^ 2 by ring,
          show (A + 2 * g) ^ 2 = A ^ 2 + 4 * A * g + 4 * g ^ 2 by ring]
      have hB : D ^ 2 * x ≤ 16 * (2 * (t ^ 2 / k + 2 * t * g) + 8 * g ^ 2) * V := by
        rw [← hA2]
        have : (D / 4) ^ 2 * x = D ^ 2 * x / 16 := by ring
        rw [this] at hsq
        have hV' := mul_le_mul_of_nonneg_right hAg hV
        have e : 16 * (2 * A ^ 2 + 8 * g ^ 2) * V = 16 * ((2 * A ^ 2 + 8 * g ^ 2) * V) := by ring
        rw [e]; linarith
      set B := 2 * (t ^ 2 / k + 2 * t * g) + 8 * g ^ 2 with hBdef
      have hB0 : 0 ≤ B := by positivity
      have hlam_x : x * (lam * D) * D ≤ 16 * B * D := by
        have h1 : lam * (D ^ 2 * x) ≤ lam * (16 * B * V) := mul_le_mul_of_nonneg_left hB hlam.le
        have h2 : 16 * B * (lam * V) ≤ 16 * B * D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        calc x * (lam * D) * D = lam * (D ^ 2 * x) := by ring
          _ ≤ lam * (16 * B * V) := h1
          _ = 16 * B * (lam * V) := by ring
          _ ≤ 16 * B * D := h2
      have hxB : x * (lam * D) ≤ 16 * B := le_of_mul_le_mul_right hlam_x hDp
      have hB1 : 16 * B * k ≤ 64 * t ^ 2 + 160 * k ^ 2 * g ^ 2 := by
        have e : 16 * B * k = 32 * t ^ 2 + 64 * t * g * k + 128 * g ^ 2 * k := by
          rw [hBdef]; field_simp; ring
        rw [e]
        have hkk : k ≤ k ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hk0.le hk
        have : g ^ 2 * k ≤ g ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left hkk (sq_nonneg g)
        have y := sq_nonneg (t - g * k)
        have e2 : (t - g * k) ^ 2 = t ^ 2 - 2 * (t * g * k) + k ^ 2 * g ^ 2 := by ring
        have e3 : 64 * t * g * k = 64 * (t * g * k) := by ring
        have e4 : 128 * g ^ 2 * k = 128 * (g ^ 2 * k) := by ring
        have e5 : 160 * k ^ 2 * g ^ 2 = 32 * (k ^ 2 * g ^ 2) + 128 * (g ^ 2 * k ^ 2) := by ring
        rw [e3, e4, e5]
        linarith
      have hB2 : 64 * t ^ 2 ≤ 80 * t * D := by
        have hlv := mul_nonneg hlam.le hV
        have htD : t ≤ D := by rw [hD]; linarith
        have : t * t ≤ t * D := mul_le_mul_of_nonneg_left htD ht
        have e : 80 * t * D = 80 * (t * D) := by ring
        have := mul_nonneg ht ht
        rw [e, sq]; linarith
      have h8 : x * (lam * D) * k ≤ (80 * t * D / k + 160 * k * g ^ 2) * k := by
        have e : (80 * t * D / k + 160 * k * g ^ 2) * k = 80 * t * D + 160 * k ^ 2 * g ^ 2 := by
          field_simp
        rw [e]
        have := mul_le_mul_of_nonneg_right hxB hk0.le
        linarith
      exact le_of_mul_le_mul_right h8 hk0
  · 
    have hV0 : V = 0 := by
      have : lam * V = 0 := by linarith [mul_nonneg hlam.le hV]
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hx0 : x ≤ 0 := hV0 ▸ hxV
    linarith
theorem lemma42_explicit (v : ι → ℂ) (lam t : ℝ) (ν ξ P : Matrix ι ι ℂ) (k : ℕ)
    (hlam : 0 < lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian) (hk : 1 ≤ k)
    (hP : IsTopKProj ((lam : ℂ) • vecMulVec v (star v) + ν + ξ) P k) (ht : ν.trace.re ≤ t) :
    normSq2 ((1 - P) *ᵥ v) ≤ 80 * t / (lam * k) + 160 * k * ‖ξ‖ ^ 2 / (lam * (lam * normSq2 v + t)) := by
  have h2 := pruning_linear v lam t ν ξ P k hlam hν hξ hk hP ht
  have h4 := eq4_core v lam t ν ξ P k hlam hν hξ hk hP ht
  have hP' := hP
  obtain ⟨⟨hPP, hPH⟩, -, -, -⟩ := hP'
  have hxV : normSq2 ((1 - P) *ᵥ v) ≤ normSq2 v := by
    have hQQ : (1 - P) * (1 - P) = 1 - P := IsIdempotentElem.one_sub hPP
    have hQH : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPH]
    have e : v = (1 - P) *ᵥ v + P *ᵥ v := by rw [sub_mulVec, one_mulVec]; abel
    have hor : star ((1 - P) *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
      rw [← ip_herm hQH, mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self,
        zero_mulVec, dotProduct_zero]
    have := pyth _ _ hor
    rw [← e] at this
    have := normSq2_nonneg (P *ᵥ v)
    linarith
  have hT0 : 0 ≤ ν.trace.re := trace_re_nonneg_of_psd hν
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact real_l42 lam (normSq2 v) _ t k ‖ξ‖ _ hlam hk' (normSq2_nonneg _) (normSq2_nonneg _)
    (le_trans hT0 ht) (norm_nonneg _) rfl h2 h4 hxV
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (lam t : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ) (k : ℕ),
      0 < lam → ν.PosSemidef → ξ.IsHermitian → 1 ≤ k →
      IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) Pj k →
      (Matrix.trace ν).re ≤ t →
      normSq2 ((1 - Pj).mulVec v) ≤
        80 * t / (lam * k) + 160 * k * opNorm ξ ^ 2 / (lam * (lam * normSq2 v + t)) := by
  intro ι _ _ v lam t ν ξ Pj k hlam hν hξ hk hP ht
  exact QuantumOnePCA369.PauliPCA.SPECaux.lemma42_explicit v lam t ν ξ Pj k hlam hν hξ hk hP ht
