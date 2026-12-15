-- Prove2me | solution 1 for ClonableQMASep.Main.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:57:15.953509+00:00
-- url     : https://prove2.me/submissions/d17e3a15-347d-4f46-bd15-885c2b58dd0a

import Definitions.hex_21.hex_e1.Def_ClonableQMASep_Main_QueryModel

set_option autoImplicit false

open scoped ComplexConjugate Matrix ComplexOrder

set_option linter.unusedSectionVars false

namespace L1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def N2 (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

lemma N2_eq_re (v : ι → ℂ) : (N2 v : ℂ) = star v ⬝ᵥ v := by
  simp only [N2, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma N2_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    N2 (U *ᵥ v) = N2 v := by
  have h1 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  apply Complex.ofReal_injective
  rw [N2_eq_re, N2_eq_re, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1,
    Matrix.vecMul_one]

lemma N2_nonneg (v : ι → ℂ) : 0 ≤ N2 v := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

lemma N2_eq_norm (v : ι → ℂ) : N2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [N2, Complex.normSq_eq_norm_sq]

lemma conj_dot (a b : ι → ℂ) : conj (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma abs_dot_le (a b : ι → ℂ) : ‖star a ⬝ᵥ b‖ ≤ Real.sqrt (N2 a) * Real.sqrt (N2 b) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  rw [N2_eq_norm, N2_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact h

lemma re_dot_le (a b : ι → ℂ) : |(star a ⬝ᵥ b).re| ≤ Real.sqrt (N2 a) * Real.sqrt (N2 b) :=
  (Complex.abs_re_le_norm _).trans (abs_dot_le a b)

lemma re_swap (u v : ι → ℂ) : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
  rw [← conj_dot u v, Complex.conj_re]

lemma N2_sub (u v : ι → ℂ) : N2 (u - v) = N2 u + N2 v - 2 * (star u ⬝ᵥ v).re := by
  have h := N2_eq_re (u - v)
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← N2_eq_re, ← N2_eq_re,
    ← conj_dot v u] at h
  have := congrArg Complex.re h
  simp at this
  linarith [re_swap u v]

lemma N2_add (u v : ι → ℂ) : N2 (u + v) = N2 u + N2 v + 2 * (star u ⬝ᵥ v).re := by
  have h := N2_eq_re (u + v)
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, ← N2_eq_re, ← N2_eq_re,
    ← conj_dot v u] at h
  have := congrArg Complex.re h
  simp at this
  linarith [re_swap u v]

/-- projective probabilities -/
lemma proj_diff (P : Matrix ι ι ℂ) (hP1 : Pᴴ = P) (hP2 : P * P = P) (u v : ι → ℂ)
    (hu : N2 u = 1) (hv : N2 v = 1) :
    |N2 (P *ᵥ u) - N2 (P *ᵥ v)| ≤ Real.sqrt (N2 (u - v)) := by
  have key : ∀ a : ι → ℂ, (N2 (P *ᵥ a) : ℂ) = star a ⬝ᵥ (P *ᵥ a) := by
    intro a
    rw [N2_eq_re, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP1, hP2,
      ← Matrix.dotProduct_mulVec]
  set R : Matrix ι ι ℂ := (2:ℂ) • P - 1 with hR
  have h2 : star (2:ℂ) = 2 := by simp
  have hRR : Rᴴ * R = 1 := by
    rw [hR, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP1, Matrix.conjTranspose_one, h2,
      sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hP2, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    module
  have N2R : ∀ a, N2 (R *ᵥ a) = N2 a := by
    intro a; apply Complex.ofReal_injective
    rw [N2_eq_re, N2_eq_re, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hRR, Matrix.vecMul_one]
  have hsym : ∀ a b : ι → ℂ, (star b ⬝ᵥ (P *ᵥ a)) = conj (star a ⬝ᵥ (P *ᵥ b)) := by
    intro a b
    rw [conj_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hP1]
  have hPR : P = (1/2 : ℂ) • (R + 1) := by
    rw [hR, sub_add_cancel, smul_smul]; norm_num
  have e1 : (star (u + v) ⬝ᵥ (P *ᵥ (u - v))).re = N2 (P *ᵥ u) - N2 (P *ᵥ v) := by
    have hu' := congrArg Complex.re (key u)
    have hv' := congrArg Complex.re (key v)
    simp only [Complex.ofReal_re] at hu' hv'
    rw [hu', hv', Matrix.mulVec_sub, star_add, add_dotProduct, dotProduct_sub, dotProduct_sub,
      hsym u v]
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re]
    ring
  have e2 : (star (u + v) ⬝ᵥ (u - v)).re = 0 := by
    rw [star_add, add_dotProduct, dotProduct_sub, dotProduct_sub, ← N2_eq_re, ← N2_eq_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, hu, hv]
    rw [re_swap v u]; ring
  have e3 : (star (u + v) ⬝ᵥ (P *ᵥ (u - v))).re =
      (star (u + v) ⬝ᵥ (R *ᵥ (u - v))).re / 2 := by
    rw [hPR, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul, Complex.mul_re]
    simp only [Complex.add_re, e2]
    norm_num; ring
  have cs := re_dot_le (u + v) (R *ᵥ (u - v))
  rw [N2R] at cs
  have hx := N2_sub u v
  have hy := N2_add u v
  rw [hu, hv] at hx hy
  set r := (star u ⬝ᵥ v).re
  set d := N2 (P *ᵥ u) - N2 (P *ᵥ v)
  have hd : |d| ≤ Real.sqrt (N2 (u + v)) * Real.sqrt (N2 (u - v)) / 2 := by
    rw [← e1, e3, abs_div, abs_two]; linarith
  rw [← Real.sqrt_mul (N2_nonneg _)] at hd
  apply Real.abs_le_sqrt
  have h0 : 0 ≤ |d| := abs_nonneg _
  have hm : 0 ≤ N2 (u + v) * N2 (u - v) := mul_nonneg (N2_nonneg _) (N2_nonneg _)
  have hsq : |d| ^ 2 ≤ N2 (u + v) * N2 (u - v) / 4 := by
    have := pow_le_pow_left₀ h0 hd 2
    rw [div_pow, Real.sq_sqrt hm] at this; linarith
  rw [← sq_abs]
  rw [hx, hy] at hsq
  nlinarith [sq_nonneg (1 - r)]



lemma traceNorm_le (A : Matrix ι ι ℂ) (hr : A.rank ≤ 2) :
    ClonableQMASep.Main.traceNorm A ≤ Real.sqrt (2 * ∑ i, ∑ j, Complex.normSq (A i j)) := by
  set hB := Matrix.isHermitian_conjTranspose_mul_self A
  set μ := hB.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  set s := Finset.univ.filter (fun i => μ i ≠ 0)
  have hs : s.card ≤ 2 := by
    have h1 := hB.rank_eq_card_non_zero_eigs
    rw [Matrix.rank_conjTranspose_mul_self, Fintype.card_subtype] at h1
    rw [← hμ] at h1
    have := h1.symm.trans_le hr
    convert this using 2
  have hsum : ∑ i, μ i = ∑ i, ∑ j, Complex.normSq (A i j) := by
    have ht := hB.trace_eq_sum_eigenvalues
    have : (Matrix.trace (Aᴴ * A)).re = ∑ i, μ i := by
      rw [ht, Complex.re_sum]; rfl
    rw [← this, Matrix.trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp
  have h1 : ClonableQMASep.Main.traceNorm A = ∑ i ∈ s, Real.sqrt (μ i) := by
    unfold ClonableQMASep.Main.traceNorm
    rw [Finset.sum_filter_of_ne]
    intro i _ h hi; apply h; rw [hi, Real.sqrt_zero]
  have h2 : (∑ i ∈ s, Real.sqrt (μ i)) ^ 2 ≤ 2 * ∑ i, μ i := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => Real.sqrt (μ i))
    simp only [Real.sq_sqrt (hμ0 _)] at this
    have h3 : ∑ i ∈ s, μ i ≤ ∑ i, μ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hμ0 i
    have h4 : (0:ℝ) ≤ ∑ i ∈ s, μ i := Finset.sum_nonneg fun i _ => hμ0 i
    calc _ ≤ (s.card : ℝ) * ∑ i ∈ s, μ i := this
      _ ≤ 2 * ∑ i ∈ s, μ i := by
          apply mul_le_mul_of_nonneg_right _ h4; exact_mod_cast hs
      _ ≤ _ := by linarith
  rw [h1, ← hsum]
  apply Real.le_sqrt_of_sq_le h2

lemma pure_rank (u v : ι → ℂ) :
    (Matrix.of (fun i j => u i * conj (u j)) - Matrix.of (fun i j => v i * conj (v j))).rank ≤ 2 := by
  have : (Matrix.of (fun i j => u i * conj (u j)) - Matrix.of (fun i j => v i * conj (v j))) =
      (Matrix.of fun i (k : Fin 2) => ![u i, v i] k) *
        (Matrix.of fun (k : Fin 2) j => ![conj (u j), -conj (v j)] k) := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [this]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans (by simp)

lemma frob (u v : ι → ℂ) (hu : N2 u = 1) (hv : N2 v = 1) :
    ∑ i, ∑ j, Complex.normSq (u i * conj (u j) - v i * conj (v j)) =
      2 - 2 * Complex.normSq (star u ⬝ᵥ v) := by
  apply Complex.ofReal_injective
  have hu' := N2_eq_re u
  have hv' := N2_eq_re v
  rw [hu] at hu'; rw [hv] at hv'
  simp only [dotProduct, Pi.star_apply, Complex.star_def] at hu' hv'
  have hz : conj (∑ i, conj (u i) * v i) = ∑ i, conj (v i) * u i := by
    simp [map_sum, mul_comm]
  have E : ∑ i, ∑ j, (Complex.normSq (u i * conj (u j) - v i * conj (v j)) : ℂ) =
      (∑ i, conj (u i) * u i) * (∑ j, conj (u j) * u j) -
        (∑ i, conj (u i) * v i) * (∑ j, conj (v j) * u j) -
        (∑ i, conj (v i) * u i) * (∑ j, conj (u j) * v j) +
        (∑ i, conj (v i) * v i) * (∑ j, conj (v j) * v j) := by
    simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  push_cast
  rw [E, ← hu', ← hv', ← hz]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  rw [Complex.normSq_eq_conj_mul_self]
  push_cast
  ring

lemma td_le (u v : ι → ℂ) (hu : N2 u = 1) (hv : N2 v = 1) :
    ClonableQMASep.Main.traceNorm (Matrix.of (fun i j => u i * conj (u j)) - Matrix.of (fun i j => v i * conj (v j))) / 2
      ≤ Real.sqrt (N2 (u - v)) := by
  have h := traceNorm_le _ (pure_rank u v)
  simp only [Matrix.sub_apply, Matrix.of_apply] at h
  rw [frob u v hu hv] at h
  have hx := N2_sub u v
  rw [hu, hv] at hx
  have hr := Complex.re_sq_le_normSq (star u ⬝ᵥ v)
  have : Real.sqrt (2 * (2 - 2 * Complex.normSq (star u ⬝ᵥ v))) ≤ 2 * Real.sqrt (N2 (u - v)) := by
    rw [show (2:ℝ) * Real.sqrt (N2 (u - v)) = Real.sqrt (4 * N2 (u - v)) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [hx]; nlinarith [sq_nonneg (1 - (star u ⬝ᵥ v).re)]
  linarith


lemma nm_eq (v : ι → ℂ) : Real.sqrt (N2 v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [N2_eq_norm, Real.sqrt_sq (norm_nonneg _)]

lemma nm_tri (a b c : ι → ℂ) :
    Real.sqrt (N2 (a - c)) ≤ Real.sqrt (N2 (a - b)) + Real.sqrt (N2 (b - c)) := by
  rw [nm_eq, nm_eq, nm_eq]
  have : (WithLp.toLp 2 (a - c) : EuclideanSpace ℂ ι) =
      WithLp.toLp 2 (a - b) + WithLp.toLp 2 (b - c) := by
    rw [← WithLp.toLp_add]; congr 1; abel
  rw [this]; exact norm_add_le _ _

end L1

namespace L1H

open ClonableQMASep.Main L1

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {r : ℕ}

abbrev R' (r : ℕ) := Fin r → ZMod 2

def sig (h : X → R' r) : (X × R' r × W) ≃ (X × R' r × W) where
  toFun p := (p.1, p.2.1 - h p.1, p.2.2)
  invFun p := (p.1, p.2.1 + h p.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

lemma N2_oracle (h : X → R' r) (ψ : X × R' r × W → ℂ) : N2 (oracleApply h ψ) = N2 ψ := by
  unfold N2
  exact Equiv.sum_comp (sig h) (fun q => Complex.normSq (ψ q))

lemma normSq_sub_le (a b : ℂ) : Complex.normSq (a - b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  have h1 := Complex.normSq_sub a b
  have h2 := Complex.normSq_add a b
  have h3 := Complex.normSq_nonneg (a + b)
  linarith

lemma oracle_diff (f g : X → R' r) (S : Set X) (hfg : ∀ x, x ∉ S → f x = g x)
    (u : X × R' r × W → ℂ) :
    N2 (oracleApply f u - oracleApply g u) ≤ 4 * queryWeight S u := by
  classical
  have hq : ∀ h : X → R' r, ∑ p : X × R' r × W, (if p.1 ∈ S then Complex.normSq (u (sig h p)) else 0)
      = queryWeight S u := by
    intro h
    unfold queryWeight
    have := Equiv.sum_comp (sig h) (fun q => if q.1 ∈ S then Complex.normSq (u q) else 0)
    simp only [sig, Equiv.coe_fn_mk] at this ⊢
    refine Eq.trans ?_ (this.trans ?_) <;>
      (refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp_all)
  unfold N2
  calc ∑ p, Complex.normSq ((oracleApply f u - oracleApply g u) p)
      ≤ ∑ p : X × R' r × W, ((2 * if p.1 ∈ S then Complex.normSq (u (sig f p)) else 0) +
          (2 * if p.1 ∈ S then Complex.normSq (u (sig g p)) else 0)) := by
        apply Finset.sum_le_sum
        intro p _
        by_cases hp : p.1 ∈ S
        · simp only [hp, if_true, Pi.sub_apply, oracleApply]
          exact normSq_sub_le _ _
        · simp only [hp, if_false, Pi.sub_apply, oracleApply, hfg p.1 hp, sub_self, mul_zero,
            add_zero, Complex.normSq_zero, le_refl]
    _ = 4 * queryWeight S u := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq f, hq g]; ring

lemma N2_step (A : QueryAlgo X (R' r) W) (h : X → R' r) (ψ₀ : X × R' r × W → ℂ)
    (hψ₀ : N2 ψ₀ = 1) : ∀ k, N2 (stepState A h ψ₀ k) = 1 := by
  intro k
  induction k with
  | zero => simp only [stepState]; rw [N2_unitary _ (A.unitary 0), hψ₀]
  | succ k ih =>
    simp only [stepState]
    split_ifs with hk
    · rw [N2_unitary _ (A.unitary _), N2_oracle, ih]
    · exact ih

lemma hybrid (f g : X → R' r) (S : Set X) (hfg : ∀ x, x ∉ S → f x = g x)
    (A : QueryAlgo X (R' r) W) (ψ₀ : X × R' r × W → ℂ) :
    ∀ k, k ≤ A.T → Real.sqrt (N2 (stepState A f ψ₀ k - stepState A g ψ₀ k)) ≤
      2 * ∑ t ∈ Finset.range k, Real.sqrt (queryWeight S (stepState A f ψ₀ t)) := by
  intro k
  induction k with
  | zero => intro _; simp [stepState, N2]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    simp only [stepState, dif_pos hk]
    rw [← Matrix.mulVec_sub, N2_unitary _ (A.unitary _)]
    set u := stepState A f ψ₀ k
    set v := stepState A g ψ₀ k
    have t1 := nm_tri (oracleApply f u) (oracleApply g u) (oracleApply g v)
    have e : oracleApply g u - oracleApply g v = oracleApply g (u - v) := rfl
    rw [e, N2_oracle] at t1
    have t2 : Real.sqrt (N2 (oracleApply f u - oracleApply g u)) ≤
        2 * Real.sqrt (queryWeight S u) := by
      calc _ ≤ Real.sqrt (4 * queryWeight S u) := Real.sqrt_le_sqrt (oracle_diff f g S hfg u)
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    rw [Finset.sum_range_succ]
    linarith

end L1H

open ClonableQMASep.Main L1 L1H

theorem solution {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {r : ℕ}
    (f g : X → (Fin r → ZMod 2)) (S : Set X) (hfg : ∀ x, x ∉ S → f x = g x)
    (A : QueryAlgo X (Fin r → ZMod 2) W) (ψ₀ : X × (Fin r → ZMod 2) × W → ℂ)
    (hψ₀ : ∑ q, Complex.normSq (ψ₀ q) = 1) :
    traceDist (pureDM (stepState A f ψ₀ A.T)) (pureDM (stepState A g ψ₀ A.T)) ≤
        2 * ∑ t : Fin A.T, Real.sqrt (queryWeight S (stepState A f ψ₀ t.val)) ∧
      2 * ∑ t : Fin A.T, Real.sqrt (queryWeight S (stepState A f ψ₀ t.val)) ≤
        2 * Real.sqrt ((A.T : ℝ) * ∑ t : Fin A.T, queryWeight S (stepState A f ψ₀ t.val)) ∧
      ∀ P : Matrix (X × (Fin r → ZMod 2) × W) (X × (Fin r → ZMod 2) × W) ℂ, IsProjector P →
        |projProb P (stepState A f ψ₀ A.T) - projProb P (stepState A g ψ₀ A.T)| ≤
          2 * ∑ t : Fin A.T, Real.sqrt (queryWeight S (stepState A f ψ₀ t.val)) := by
  have hψ : N2 ψ₀ = 1 := hψ₀
  have hu := N2_step A f ψ₀ hψ A.T
  have hv := N2_step A g ψ₀ hψ A.T
  have hh := hybrid f g S hfg A ψ₀ A.T le_rfl
  rw [Finset.sum_range] at hh
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ hh
    exact td_le _ _ hu hv
  · have qnn : ∀ t : Fin A.T, 0 ≤ queryWeight S (stepState A f ψ₀ t.val) := by
      intro t; unfold queryWeight
      exact Finset.sum_nonneg fun p _ => by split_ifs <;> simp [Complex.normSq_nonneg]
    have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin A.T))
      (f := fun _ => (1:ℝ)) (g := fun t => queryWeight S (stepState A f ψ₀ t.val))
      (fun _ => zero_le_one) qnn
    simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    linarith
  · intro P hP
    exact le_trans (proj_diff P hP.1 hP.2 _ _ hu hv) hh
