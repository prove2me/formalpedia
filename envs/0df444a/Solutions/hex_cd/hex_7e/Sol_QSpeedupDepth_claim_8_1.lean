-- Prove2me | solution 1 for QSpeedupDepth.claim_8_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:05:39.225237+00:00
-- url     : https://prove2.me/submissions/2afaaa02-393c-4dd3-ac3e-f189b2bba0c3

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

open QSpeedupDepth

namespace C81

open Matrix

/-! ## Generic tensor powers over `Fin k` -/

section Gen
variable {β : Type} [Fintype β]

/-- `k`-fold tensor power of a vector. -/
def vtp (k : ℕ) (v : β → ℂ) : (Fin k → β) → ℂ := fun b => ∏ c, v (b c)

/-- Tensor product of `k` matrices. -/
def mprod (k : ℕ) (A : Fin k → Matrix β β ℂ) : Matrix (Fin k → β) (Fin k → β) ℂ :=
  Matrix.of fun i j => ∏ c, A c (i c) (j c)

lemma mprod_mul (k : ℕ) (A B : Fin k → Matrix β β ℂ) :
    mprod k A * mprod k B = mprod k (fun c => A c * B c) := by
  ext i j
  simp only [mprod, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

lemma mprod_conjTranspose (k : ℕ) (A : Fin k → Matrix β β ℂ) :
    (mprod k A)ᴴ = mprod k (fun c => (A c)ᴴ) := by
  ext i j
  simp [mprod, conjTranspose_apply]

lemma mprod_one [DecidableEq β] (k : ℕ) : mprod k (fun _ => (1 : Matrix β β ℂ)) = 1 := by
  ext i j
  simp only [mprod, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma mprod_mulVec_vtp (k : ℕ) (M : Matrix β β ℂ) (v : β → ℂ) :
    mprod k (fun _ => M) *ᵥ vtp k v = vtp k (M *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mprod, vtp, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

lemma dot_vtp (k : ℕ) (A : Fin k → Matrix β β ℂ) (v : β → ℂ) :
    star (vtp k v) ⬝ᵥ (mprod k A *ᵥ vtp k v) = ∏ c, star v ⬝ᵥ (A c *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, mprod, vtp, Matrix.of_apply, Pi.star_apply, star_prod]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma sum_vtp_sq (k : ℕ) (v : β → ℂ) :
    ∑ i, ‖vtp k v i‖ ^ 2 = (∑ b, ‖v b‖ ^ 2) ^ k := by
  simp only [vtp, norm_prod, ← Finset.prod_pow]
  rw [← Fin.prod_const k (∑ b, ‖v b‖ ^ 2), Fintype.prod_sum]

end Gen

/-! ## Linear isometries from unitary matrices, and matrices of linear isometries -/

section LIE
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma norm_sq_eq (w : EuclideanSpace ℂ ι) : ‖w‖ ^ 2 = ∑ b, ‖w b‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)]

lemma norm_sq_eq_dot (f : ι → ℂ) : ((∑ b, ‖f b‖ ^ 2 : ℝ) : ℂ) = star f ⬝ᵥ f := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.conj_mul']

lemma unitary_dot (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (f : ι → ℂ) :
    star (M *ᵥ f) ⬝ᵥ (M *ᵥ f) = star f ⬝ᵥ f := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, hM, Matrix.vecMul_one]

/-- The linear isometry equivalence `w ↦ M w` of a unitary matrix. -/
noncomputable def lieOf (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun w := WithLp.toLp 2 (M *ᵥ WithLp.ofLp w)
  invFun w := WithLp.toLp 2 (Mᴴ *ᵥ WithLp.ofLp w)
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' c x := by simp [Matrix.mulVec_smul]
  left_inv w := by
    simp only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, WithLp.toLp_ofLp]
  right_inv w := by
    have hM' : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
    simp only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hM', Matrix.one_mulVec, WithLp.toLp_ofLp]
  norm_map' w := by
    have h1 := norm_sq_eq_dot (M *ᵥ WithLp.ofLp w)
    have h2 := norm_sq_eq_dot (WithLp.ofLp w)
    rw [unitary_dot M hM] at h1
    have h3 : (∑ b, ‖(M *ᵥ WithLp.ofLp w) b‖ ^ 2 : ℝ) = ∑ b, ‖(WithLp.ofLp w) b‖ ^ 2 := by
      exact_mod_cast h1.trans h2.symm
    have e1 : ‖(WithLp.toLp 2 (M *ᵥ WithLp.ofLp w) : EuclideanSpace ℂ ι)‖ ^ 2 =
        ∑ b, ‖(M *ᵥ WithLp.ofLp w) b‖ ^ 2 := norm_sq_eq _
    have e2 : ‖w‖ ^ 2 = ∑ b, ‖(WithLp.ofLp w) b‖ ^ 2 := norm_sq_eq w
    have e3 := e1.trans (h3.trans e2.symm)
    have := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp e3
    exact this

lemma lieOf_apply (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (w : EuclideanSpace ℂ ι) (b : ι) :
    (lieOf M hM w) b = (M *ᵥ WithLp.ofLp w) b := rfl

/-- The matrix of a linear map on `EuclideanSpace`. -/
noncomputable def matOf (V : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun b b' => (V (EuclideanSpace.single b' 1)) b

lemma matOf_mulVec (V : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ ι) :
    matOf V *ᵥ WithLp.ofLp w = WithLp.ofLp (V w) := by
  have hw : w = ∑ b', (WithLp.ofLp w b') • EuclideanSpace.single b' (1 : ℂ) := by
    ext b
    simp [PiLp.single_apply, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  ext b
  simp only [map_sum, map_smul, Matrix.mulVec, dotProduct, matOf, Matrix.of_apply]
  simp [Finset.sum_apply, mul_comm]

lemma matOf_unitary (V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (matOf V.toLinearEquiv.toLinearMap)ᴴ * matOf V.toLinearEquiv.toLinearMap = 1 := by
  ext b1 b2
  have h := V.inner_map_map (EuclideanSpace.single b1 (1 : ℂ)) (EuclideanSpace.single b2 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simp only [RCLike.inner_apply] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, matOf, Matrix.of_apply, Matrix.one_apply]
  have h2 : ∑ b, star ((V (EuclideanSpace.single b1 (1 : ℂ))) b) *
      (V (EuclideanSpace.single b2 (1 : ℂ))) b =
      (starRingEnd ℂ) 1 * (EuclideanSpace.single b2 (1 : ℂ)).ofLp b1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [RCLike.star_def, mul_comm]
  calc (∑ j, star ((V.toLinearEquiv.toLinearMap (EuclideanSpace.single b1 (1 : ℂ))).ofLp j) *
        (V.toLinearEquiv.toLinearMap (EuclideanSpace.single b2 (1 : ℂ))).ofLp j)
      = ∑ b, star ((V (EuclideanSpace.single b1 (1 : ℂ))) b) *
          (V (EuclideanSpace.single b2 (1 : ℂ))) b := rfl
    _ = (starRingEnd ℂ) 1 * (EuclideanSpace.single b2 (1 : ℂ)).ofLp b1 := h2
    _ = if b1 = b2 then 1 else 0 := by simp [PiLp.single_apply, eq_comm]

end LIE

/-! ## The amplified algorithm: registers and states -/

section Amp
open ParallelQueryAlg

variable {N t d : ℕ}

/-- `QBasis N (k t) (anc^k) ≃ (Fin k → QBasis N t anc)`: register `(c, p)` of copy `c`. -/
def sig (N t anc k : ℕ) : QBasis N (k * t) (anc ^ k) ≃ (Fin k → QBasis N t anc) :=
  (Equiv.prodCongr ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (RegBasis N))).trans
      (Equiv.curry (Fin k) (Fin t) (RegBasis N))) finFunctionFinEquiv.symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm

lemma sig_reg (N t anc k : ℕ) (b : QBasis N (k * t) (anc ^ k)) (c : Fin k) (p : Fin t) :
    ((sig N t anc k b) c).1 p = b.1 (finProdFinEquiv (c, p)) := rfl

lemma phase_sig {anc k : ℕ} (x : Cube N) (b : QBasis N (k * t) (anc ^ k)) :
    phase x b = ∏ c, phase x (sig N t anc k b c) := by
  unfold phase
  rw [← Fintype.prod_equiv finProdFinEquiv (fun q : Fin k × Fin t =>
      if (x (b.1 (finProdFinEquiv q)).1 && (b.1 (finProdFinEquiv q)).2) then (-1 : ℂ) else 1)
      (fun j => if (x (b.1 j).1 && (b.1 j).2) then (-1 : ℂ) else 1) (fun q => rfl)]
  rw [Fintype.prod_prod_type]
  rfl

lemma mem_qset_sig {anc k : ℕ} (b : QBasis N (k * t) (anc ^ k)) (i : Fin N) :
    i ∈ qset b ↔ ∃ c, i ∈ qset (sig N t anc k b c) := by
  simp only [qset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, ?_⟩
    rw [sig_reg, Prod.mk.eta, Equiv.apply_symm_apply]
    exact hj
  · rintro ⟨c, p, hp⟩
    exact ⟨finProdFinEquiv (c, p), by rw [← hp, sig_reg]⟩

/-- The `k`-fold tensor power of a state, on `k t` registers. -/
noncomputable def stp {anc : ℕ} (k : ℕ) (v : QState N t anc) : QState N (k * t) (anc ^ k) :=
  WithLp.toLp 2 (fun b => vtp k (WithLp.ofLp v) (sig N t anc k b))

lemma stp_apply {anc : ℕ} (k : ℕ) (v : QState N t anc) (b : QBasis N (k * t) (anc ^ k)) :
    stp k v b = ∏ c, v (sig N t anc k b c) := rfl

lemma norm_sq_stp {anc : ℕ} (k : ℕ) (v : QState N t anc) :
    ‖stp k v‖ ^ 2 = (‖v‖ ^ 2) ^ k := by
  rw [norm_sq_eq, norm_sq_eq]
  have h := sum_vtp_sq k (WithLp.ofLp v)
  rw [← h]
  exact Fintype.sum_equiv (sig N t anc k) _ _ (fun b => rfl)

lemma oracle_stp {anc : ℕ} (k : ℕ) (x : Cube N) (v : QState N t anc) :
    oracle x (stp k v) = stp k (oracle x v) := by
  ext b
  simp only [oracle, stp, PiLp.toLp_apply, vtp, phase_sig]
  rw [← Finset.prod_mul_distrib]

/-- The `k`-fold tensor power of a linear isometry. -/
noncomputable def utp {anc : ℕ} (k : ℕ) (V : QState N t anc ≃ₗᵢ[ℂ] QState N t anc) :
    QState N (k * t) (anc ^ k) ≃ₗᵢ[ℂ] QState N (k * t) (anc ^ k) :=
  lieOf ((mprod k (fun _ => matOf V.toLinearEquiv.toLinearMap)).submatrix (sig N t anc k)
      (sig N t anc k)) (by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, mprod_conjTranspose, mprod_mul,
      matOf_unitary, mprod_one, submatrix_one_equiv])

lemma utp_stp {anc : ℕ} (k : ℕ) (V : QState N t anc ≃ₗᵢ[ℂ] QState N t anc) (v : QState N t anc) :
    utp k V (stp k v) = stp k (V v) := by
  ext b
  rw [utp, lieOf_apply, submatrix_mulVec_equiv]
  have h1 : (WithLp.ofLp (stp k v) ∘ (sig N t anc k).symm) = vtp k (WithLp.ofLp v) := by
    funext β
    simp [stp]
  rw [h1, mprod_mulVec_vtp, matOf_mulVec]
  rfl

end Amp

/-! ## The amplified algorithm with a given final measurement -/

section Amp2
open ParallelQueryAlg

variable {N t d : ℕ}

lemma norm_oracle {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  have hph : ∀ b : QBasis N t anc, ‖phase x b‖ = 1 := by
    intro b
    unfold phase
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs <;> simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [oracle, PiLp.toLp_apply, norm_mul, hph, one_mul]

lemma norm_preAux (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (j : ℕ) (h : j < d), ‖A.preAux x j h‖ = 1
  | 0, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map]
      exact A.init_norm
  | j + 1, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map, norm_oracle]
      exact norm_preAux A x j (Nat.lt_of_succ_lt h)

lemma norm_psi_le (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) : ‖A.psi r x‖ ≤ 1 := by
  unfold psi
  split_ifs with h
  · exact (norm_preAux A x _ _).le
  · simp

lemma norm_finalState (A : ParallelQueryAlg N t d) (x : Cube N) : ‖A.finalState x‖ = 1 := by
  unfold finalState
  split_ifs with h
  · rw [norm_oracle]
    unfold psi
    rw [dif_pos ⟨h, le_refl d⟩]
    exact norm_preAux A x _ _
  · exact A.init_norm

/-- The `k`-fold parallel repetition of `A`, with final measurement `M`. -/
noncomputable def ampWith (A : ParallelQueryAlg N t d) (k : ℕ)
    (M : QState N (k * t) (A.anc ^ k) →ₗ[ℂ] QState N (k * t) (A.anc ^ k))
    (hM : ∀ v, ‖M v‖ ≤ ‖v‖) : ParallelQueryAlg N (k * t) d where
  anc := A.anc ^ k
  init := stp k A.init
  init_norm := by
    have h := norm_sq_stp k A.init
    rw [A.init_norm, one_pow, one_pow] at h
    have h0 := norm_nonneg (stp k A.init)
    nlinarith
  U := fun r => utp k (A.U r)
  M0 := M
  M0_contr := hM

lemma ampWith_preAux (A : ParallelQueryAlg N t d) (k : ℕ)
    (M : QState N (k * t) (A.anc ^ k) →ₗ[ℂ] QState N (k * t) (A.anc ^ k))
    (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (x : Cube N) :
    ∀ (j : ℕ) (h : j < d), (ampWith A k M hM).preAux x j h = stp k (A.preAux x j h)
  | 0, h => by
      simp only [preAux]
      exact utp_stp k (A.U ⟨0, h⟩) A.init
  | j + 1, h => by
      simp only [preAux]
      rw [ampWith_preAux A k M hM x j (Nat.lt_of_succ_lt h)]
      show utp k (A.U ⟨j + 1, h⟩) (oracle x (stp k (A.preAux x j _))) = _
      rw [oracle_stp, utp_stp]

lemma stp_zero {anc : ℕ} (k : ℕ) (hk : 1 ≤ k) : stp (N := N) (t := t) (anc := anc) k 0 = 0 := by
  ext b
  simp only [stp, PiLp.toLp_apply, vtp, WithLp.ofLp_zero, Pi.zero_apply, PiLp.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) rfl

lemma ampWith_psi (A : ParallelQueryAlg N t d) (k : ℕ) (hk : 1 ≤ k)
    (M : QState N (k * t) (A.anc ^ k) →ₗ[ℂ] QState N (k * t) (A.anc ^ k))
    (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (r : ℕ) (x : Cube N) :
    (ampWith A k M hM).psi r x = stp k (A.psi r x) := by
  unfold psi
  split_ifs with h
  · exact ampWith_preAux A k M hM x _ _
  · exact (stp_zero k hk).symm

lemma ampWith_finalState (A : ParallelQueryAlg N t d) (k : ℕ) (hk : 1 ≤ k)
    (M : QState N (k * t) (A.anc ^ k) →ₗ[ℂ] QState N (k * t) (A.anc ^ k))
    (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (x : Cube N) :
    (ampWith A k M hM).finalState x = stp k (A.finalState x) := by
  unfold finalState
  split_ifs with h
  · rw [ampWith_psi A k hk M hM]
    exact oracle_stp k x (A.psi d x)
  · rfl

end Amp2

/-! ## Query weights of the repetition -/

section Weights
open ParallelQueryAlg

variable {N t d : ℕ}

lemma prod_indicator {β : Type} [Fintype β] {k : ℕ} (c : Fin k) (P : β → Prop) [DecidablePred P]
    (f : β → ℝ) (bs : Fin k → β) :
    (if P (bs c) then ∏ c', f (bs c') else 0) =
      ∏ c', (if c' = c then (if P (bs c') then 1 else 0) else 1) * f (bs c') := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ c]
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> simp

lemma ampWith_w_le (A : ParallelQueryAlg N t d) (k : ℕ) (hk : 1 ≤ k)
    (M : QState N (k * t) (A.anc ^ k) →ₗ[ℂ] QState N (k * t) (A.anc ^ k))
    (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (i : Fin N) (r : ℕ) (x : Cube N) :
    (ampWith A k M hM).w i r x ≤ k * A.w i r x := by
  unfold w
  rw [ampWith_psi A k hk M hM]
  set ψ := A.psi r x with hψ
  have hS : ∑ b, ‖ψ b‖ ^ 2 ≤ 1 := by
    rw [← norm_sq_eq]
    have := norm_psi_le A r x
    have h0 := norm_nonneg ψ
    nlinarith
  have hS0 : 0 ≤ ∑ b, ‖ψ b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hstep1 : ∀ b' : QBasis N (k * t) (A.anc ^ k),
      (if i ∈ qset b' then ‖(stp k ψ) b'‖ ^ 2 else 0) ≤
        ∑ c, (if i ∈ qset (sig N t A.anc k b' c) then
          ∏ c', ‖ψ (sig N t A.anc k b' c')‖ ^ 2 else 0) := by
    intro b'
    have hprod : ‖(stp k ψ) b'‖ ^ 2 = ∏ c', ‖ψ (sig N t A.anc k b' c')‖ ^ 2 := by
      rw [stp_apply, norm_prod, Finset.prod_pow]
    split_ifs with hq
    · obtain ⟨c, hc⟩ := (mem_qset_sig b' i).mp hq
      rw [hprod]
      have hnn : ∀ c'' ∈ Finset.univ, 0 ≤ (if i ∈ qset (sig N t A.anc k b' c'') then
          ∏ c', ‖ψ (sig N t A.anc k b' c')‖ ^ 2 else 0) := by
        intro c'' _
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => sq_nonneg _
        · exact le_refl 0
      have := Finset.single_le_sum hnn (Finset.mem_univ c)
      simpa [hc] using this
    · exact Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => sq_nonneg _
        · exact le_refl 0
  have hstep2 : ∀ c : Fin k, ∑ b' : QBasis N (k * t) (A.anc ^ k),
      (if i ∈ qset (sig N t A.anc k b' c) then ∏ c', ‖ψ (sig N t A.anc k b' c')‖ ^ 2 else 0) ≤
        ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => i ∈ qset b), ‖ψ b‖ ^ 2 := by
    intro c
    rw [Fintype.sum_equiv (sig N t A.anc k) _
      (fun bs => if i ∈ qset (bs c) then ∏ c', ‖ψ (bs c')‖ ^ 2 else 0) (fun b' => rfl)]
    simp only [prod_indicator c (fun b => i ∈ qset b) (fun b => ‖ψ b‖ ^ 2)]
    rw [← Fintype.prod_sum (fun c' b => (if c' = c then (if i ∈ qset b then 1 else 0) else 1) *
      ‖ψ b‖ ^ 2)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    simp only [if_true]
    have h1 : ∑ b, (if i ∈ qset b then (1 : ℝ) else 0) * ‖ψ b‖ ^ 2 =
        ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => i ∈ qset b), ‖ψ b‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [h1]
    have h2 : ∏ c' ∈ Finset.univ.erase c, ∑ b,
        (if c' = c then (if i ∈ qset b then (1 : ℝ) else 0) else 1) * ‖ψ b‖ ^ 2 ≤ 1 := by
      apply Finset.prod_le_one
      · intro c' hc'
        exact Finset.sum_nonneg fun b _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
      · intro c' hc'
        have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
        simp only [hne, if_false, one_mul]
        exact hS
    have h3 : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => i ∈ qset b), ‖ψ b‖ ^ 2 :=
      Finset.sum_nonneg fun b _ => sq_nonneg _
    nlinarith
  calc ∑ b ∈ Finset.univ.filter (fun b : QBasis N (k * t) (A.anc ^ k) => i ∈ qset b),
        ‖(stp k ψ) b‖ ^ 2
      = ∑ b', (if i ∈ qset b' then ‖(stp k ψ) b'‖ ^ 2 else 0) := Finset.sum_filter _ _
    _ ≤ ∑ b', ∑ c, (if i ∈ qset (sig N t A.anc k b' c) then
          ∏ c', ‖ψ (sig N t A.anc k b' c')‖ ^ 2 else 0) := Finset.sum_le_sum fun b' _ => hstep1 b'
    _ = ∑ c, ∑ b', (if i ∈ qset (sig N t A.anc k b' c) then
          ∏ c', ‖ψ (sig N t A.anc k b' c')‖ ^ 2 else 0) := Finset.sum_comm
    _ ≤ ∑ _c : Fin k, ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => i ∈ qset b),
          ‖ψ b‖ ^ 2 := Finset.sum_le_sum fun c _ => hstep2 c
    _ = k * ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => i ∈ qset b), ‖ψ b‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma ampWith_EW_le (A : ParallelQueryAlg N t d) (k : ℕ) (hk : 1 ≤ k)
    (M : QState N (k * t) (A.anc ^ k) →ₗ[ℂ] QState N (k * t) (A.anc ^ k))
    (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (i : Fin N) :
    (ampWith A k M hM).EW i ≤ k * A.EW i := by
  unfold EW EX W
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => ampWith_w_le A k hk M hM i r x

end Weights

/-! ## The threshold measurement -/

section Thresh
open ParallelQueryAlg
open scoped MatrixOrder ComplexOrder

variable {β : Type} [Fintype β] [DecidableEq β]

lemma prod_ite_split {k : ℕ} (S : Finset (Fin k)) (a b : Fin k → ℂ) :
    ∏ c, (if c ∈ S then a c else b c) = (∏ c ∈ S, a c) * ∏ c ∈ Sᶜ, b c := by
  rw [← Finset.prod_mul_prod_compl S (fun c => if c ∈ S then a c else b c)]
  congr 1
  · exact Finset.prod_congr rfl fun c hc => if_pos hc
  · exact Finset.prod_congr rfl fun c hc => if_neg (Finset.mem_compl.mp hc)

lemma mprod_add (k : ℕ) (P Q : Matrix β β ℂ) :
    mprod k (fun _ => P + Q) = ∑ S : Finset (Fin k), mprod k (fun c => if c ∈ S then P else Q) := by
  ext i j
  simp only [mprod, Matrix.of_apply, Matrix.sum_apply, Matrix.add_apply]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← prod_ite_split S (fun c => P (i c) (j c)) (fun c => Q (i c) (j c))]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs <;> rfl

lemma psd_sqrt_decomp (P : Matrix β β ℂ) (hP : P.PosSemidef) :
    P = (CFC.sqrt P)ᴴ * CFC.sqrt P := by
  have hs : (CFC.sqrt P)ᴴ = CFC.sqrt P := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  rw [hs, CFC.sqrt_mul_sqrt_self P hP.nonneg]

lemma mprod_psd (k : ℕ) (A : Fin k → Matrix β β ℂ) (hA : ∀ c, (A c).PosSemidef) :
    (mprod k A).PosSemidef := by
  have h : mprod k A = (mprod k (fun c => CFC.sqrt (A c)))ᴴ * mprod k (fun c => CFC.sqrt (A c)) := by
    rw [mprod_conjTranspose, mprod_mul]
    congr 1
    funext c
    exact psd_sqrt_decomp (A c) (hA c)
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `E = M₀†M₀` for a contraction `M₀` on `QState N t anc`, as a matrix. -/
noncomputable def Em {N t anc : ℕ} (M : QState N t anc →ₗ[ℂ] QState N t anc) :
    Matrix (QBasis N t anc) (QBasis N t anc) ℂ := (matOf M)ᴴ * matOf M

lemma Em_quad {N t anc : ℕ} (M : QState N t anc →ₗ[ℂ] QState N t anc) (v : QState N t anc) :
    star (WithLp.ofLp v) ⬝ᵥ (Em M *ᵥ WithLp.ofLp v) = ((‖M v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Em, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, matOf_mulVec,
    norm_sq_eq, norm_sq_eq_dot]

lemma Em_psd {N t anc : ℕ} (M : QState N t anc →ₗ[ℂ] QState N t anc) : (Em M).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

lemma Fm_psd {N t anc : ℕ} (M : QState N t anc →ₗ[ℂ] QState N t anc) (hM : ∀ v, ‖M v‖ ≤ ‖v‖) :
    (1 - Em M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.sub (Em_psd M).1), fun x => ?_⟩
  have h1 := Em_quad M (WithLp.toLp 2 x)
  simp only [WithLp.ofLp_toLp] at h1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1, ← norm_sq_eq_dot,
    ← norm_sq_eq (WithLp.toLp 2 x)]
  have h2 := hM (WithLp.toLp 2 x)
  have h3 : ‖M (WithLp.toLp 2 x)‖ ^ 2 ≤ ‖(WithLp.toLp 2 x : QState N t anc)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (by linarith)

/-- The threshold POVM element `Σ_{|S| ≥ ℓ} ⊗_c (E if c ∈ S else 1 − E)`. -/
noncomputable def Et {N t anc : ℕ} (M : QState N t anc →ₗ[ℂ] QState N t anc) (k ℓ : ℕ) :
    Matrix (Fin k → QBasis N t anc) (Fin k → QBasis N t anc) ℂ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => ℓ ≤ S.card),
    mprod k (fun c => if c ∈ S then Em M else 1 - Em M)

lemma Et_psd {N t anc : ℕ} (M : QState N t anc →ₗ[ℂ] QState N t anc) (hM : ∀ v, ‖M v‖ ≤ ‖v‖)
    (k ℓ : ℕ) : (Et M k ℓ).PosSemidef := by
  unfold Et
  refine Matrix.posSemidef_sum _ fun S _ => mprod_psd k _ fun c => ?_
  split_ifs
  · exact Em_psd M
  · exact Fm_psd M hM

lemma one_sub_Et_psd {N t anc : ℕ} (M : QState N t anc →ₗ[ℂ] QState N t anc)
    (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (k ℓ : ℕ) : (1 - Et M k ℓ).PosSemidef := by
  have htot : (1 : Matrix (Fin k → QBasis N t anc) (Fin k → QBasis N t anc) ℂ) =
      ∑ S : Finset (Fin k), mprod k (fun c => if c ∈ S then Em M else 1 - Em M) := by
    rw [← mprod_add, add_sub_cancel, mprod_one]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin k)))
    (fun S => ℓ ≤ S.card) (fun S => mprod k (fun c => if c ∈ S then Em M else 1 - Em M))
  have : 1 - Et M k ℓ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => ¬ ℓ ≤ S.card),
      mprod k (fun c => if c ∈ S then Em M else 1 - Em M) := by
    rw [htot, Et, ← hsplit]
    abel
  rw [this]
  refine Matrix.posSemidef_sum _ fun S _ => mprod_psd k _ fun c => ?_
  split_ifs
  · exact Em_psd M
  · exact Fm_psd M hM

end Thresh

section Meas
open ParallelQueryAlg
open scoped MatrixOrder ComplexOrder

variable {N t d : ℕ}

/-- The threshold POVM element on the registers of the repetition. -/
noncomputable def Ets (A : ParallelQueryAlg N t d) (k ℓ : ℕ) :
    Matrix (QBasis N (k * t) (A.anc ^ k)) (QBasis N (k * t) (A.anc ^ k)) ℂ :=
  (Et A.M0 k ℓ).submatrix (sig N t A.anc k) (sig N t A.anc k)

lemma Ets_psd (A : ParallelQueryAlg N t d) (k ℓ : ℕ) : (Ets A k ℓ).PosSemidef :=
  (Et_psd A.M0 A.M0_contr k ℓ).submatrix _

lemma one_sub_Ets_psd (A : ParallelQueryAlg N t d) (k ℓ : ℕ) : (1 - Ets A k ℓ).PosSemidef := by
  have h := (one_sub_Et_psd A.M0 A.M0_contr k ℓ).submatrix (sig N t A.anc k)
  convert h using 1
  ext i j
  simp [Ets, Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply]

/-- The threshold measurement operator `√E'`. -/
noncomputable def M0thr (A : ParallelQueryAlg N t d) (k ℓ : ℕ) :
    QState N (k * t) (A.anc ^ k) →ₗ[ℂ] QState N (k * t) (A.anc ^ k) where
  toFun v := WithLp.toLp 2 (CFC.sqrt (Ets A k ℓ) *ᵥ WithLp.ofLp v)
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' c x := by simp [Matrix.mulVec_smul]

lemma M0thr_norm_sq (A : ParallelQueryAlg N t d) (k ℓ : ℕ) (v : QState N (k * t) (A.anc ^ k)) :
    ((‖M0thr A k ℓ v‖ ^ 2 : ℝ) : ℂ) = star (WithLp.ofLp v) ⬝ᵥ (Ets A k ℓ *ᵥ WithLp.ofLp v) := by
  rw [norm_sq_eq, norm_sq_eq_dot]
  show star (CFC.sqrt (Ets A k ℓ) *ᵥ WithLp.ofLp v) ⬝ᵥ (CFC.sqrt (Ets A k ℓ) *ᵥ WithLp.ofLp v) = _
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
  congr 2
  rw [← Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
  exact (psd_sqrt_decomp _ (Ets_psd A k ℓ)).symm

lemma M0thr_contr (A : ParallelQueryAlg N t d) (k ℓ : ℕ) (v : QState N (k * t) (A.anc ^ k)) :
    ‖M0thr A k ℓ v‖ ≤ ‖v‖ := by
  have h1 := M0thr_norm_sq A k ℓ v
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (one_sub_Ets_psd A k ℓ)).2 (WithLp.ofLp v)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← h1, ← norm_sq_eq_dot,
    ← norm_sq_eq, ← Complex.ofReal_sub] at h2
  have h3 := Complex.zero_le_real.mp h2
  have h4 : ‖M0thr A k ℓ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num) |>.mp h4

/-- `Pr[Bin(k, p) ≥ ℓ]` written over subsets. -/
noncomputable def binT (k ℓ : ℕ) (p : ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => ℓ ≤ S.card),
    ∏ c, (if c ∈ S then p else 1 - p)

/-- The amplified algorithm with threshold `ℓ`. -/
noncomputable def amp (A : ParallelQueryAlg N t d) (k ℓ : ℕ) : ParallelQueryAlg N (k * t) d :=
  ampWith A k (M0thr A k ℓ) (M0thr_contr A k ℓ)

lemma amp_acc (A : ParallelQueryAlg N t d) (k ℓ : ℕ) (hk : 1 ≤ k) (x : Cube N) :
    (amp A k ℓ).acc x = binT k ℓ (A.acc x) := by
  have hfin := ampWith_finalState A k hk (M0thr A k ℓ) (M0thr_contr A k ℓ) x
  set Ψ := A.finalState x with hΨ
  have hnorm : ‖Ψ‖ = 1 := norm_finalState A x
  unfold acc
  apply Complex.ofReal_injective
  show (((‖M0thr A k ℓ ((amp A k ℓ).finalState x)‖ ^ 2 : ℝ)) : ℂ) = _
  have hfin' : (amp A k ℓ).finalState x = stp k Ψ := hfin
  rw [hfin', M0thr_norm_sq]
  have hv : WithLp.ofLp (stp k Ψ) = vtp k (WithLp.ofLp Ψ) ∘ (sig N t A.anc k) := rfl
  rw [hv, Ets, submatrix_mulVec_equiv]
  have hc : (vtp k (WithLp.ofLp Ψ) ∘ ⇑(sig N t A.anc k)) ∘ ⇑(sig N t A.anc k).symm =
      vtp k (WithLp.ofLp Ψ) := by
    funext β; simp
  rw [hc]
  have hdot : star (vtp k (WithLp.ofLp Ψ) ∘ ⇑(sig N t A.anc k)) ⬝ᵥ
      ((Et A.M0 k ℓ *ᵥ vtp k (WithLp.ofLp Ψ)) ∘ ⇑(sig N t A.anc k)) =
      star (vtp k (WithLp.ofLp Ψ)) ⬝ᵥ (Et A.M0 k ℓ *ᵥ vtp k (WithLp.ofLp Ψ)) := by
    simp only [dotProduct, Pi.star_apply, Function.comp_apply]
    exact Fintype.sum_equiv (sig N t A.anc k) _ _ (fun b => rfl)
  rw [hdot, Et, Matrix.sum_mulVec, dotProduct_sum]
  unfold binT
  push_cast
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [dot_vtp]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hf := Em_quad A.M0 Ψ
  split_ifs with hcS
  · rw [hf]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hf, ← norm_sq_eq_dot, ← norm_sq_eq,
      hnorm]
    push_cast
    ring

end Meas

/-! ## Binomial tails via exponential moments -/

section Binom

lemma prod_ite_pow {k : ℕ} (S : Finset (Fin k)) (u v : ℝ) :
    ∏ c, (if c ∈ S then u else v) = u ^ S.card * v ^ (k - S.card) := by
  rw [← Finset.prod_mul_prod_compl S (fun c => if c ∈ S then u else v)]
  rw [Finset.prod_congr rfl (fun c hc => if_pos hc), Finset.prod_const,
    Finset.prod_congr rfl (fun c hc => if_neg (Finset.mem_compl.mp hc)), Finset.prod_const,
    Finset.card_compl, Fintype.card_fin]

/-- `Σ_S w(S) e^{λ|S|} = (p e^λ + 1 − p)^k`. -/
lemma mgf_eq (k : ℕ) (p lam : ℝ) :
    ∑ S : Finset (Fin k), (∏ c, (if c ∈ S then p else 1 - p)) * Real.exp (lam * S.card) =
      (p * Real.exp lam + (1 - p)) ^ k := by
  rw [← Fin.prod_const k (p * Real.exp lam + (1 - p)), Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prod_ite_pow, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
    mul_pow, ← Real.exp_nat_mul]
  ring_nf

lemma weight_nonneg {k : ℕ} (S : Finset (Fin k)) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ ∏ c, (if c ∈ S then p else 1 - p) :=
  Finset.prod_nonneg fun c _ => by split_ifs <;> linarith [hp.1, hp.2]

lemma exp_le_quad (y : ℝ) (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hy
  have := (abs_le.mp h).2
  linarith

/-- Upper tail: if `ℓ ≥ k p + k u` with `0 < u ≤ 1`, then `Pr[Bin ≥ ℓ] ≤ e^{−k u²/4}`. -/
lemma binT_upper (k ℓ : ℕ) (p u : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 < u) (hu1 : u ≤ 1)
    (hℓ : k * p + k * u ≤ ℓ) : binT k ℓ p ≤ Real.exp (-(k * u ^ 2 / 4)) := by
  set lam := u / 2 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : |lam| ≤ 1 := by rw [abs_of_nonneg hlam0]; linarith
  have hstep : binT k ℓ p ≤ ∑ S : Finset (Fin k), (∏ c, (if c ∈ S then p else 1 - p)) *
      Real.exp (lam * (S.card - ℓ)) := by
    unfold binT
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun S _ => ?_
    have hw := weight_nonneg S p hp
    split_ifs with h
    · have : 1 ≤ Real.exp (lam * (S.card - ℓ)) := by
        apply Real.one_le_exp
        have : (ℓ : ℝ) ≤ S.card := by exact_mod_cast h
        nlinarith
      nlinarith
    · exact mul_nonneg hw (Real.exp_pos _).le
  have hmgf : ∑ S : Finset (Fin k), (∏ c, (if c ∈ S then p else 1 - p)) *
      Real.exp (lam * (S.card - ℓ)) = Real.exp (-(lam * ℓ)) * (p * Real.exp lam + (1 - p)) ^ k := by
    rw [← mgf_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show lam * ((S.card : ℝ) - ℓ) = -(lam * ℓ) + lam * S.card by ring, Real.exp_add]
    ring
  rw [hmgf] at hstep
  have hbase : p * Real.exp lam + (1 - p) ≤ Real.exp (p * (lam + lam ^ 2)) := by
    have h1 := exp_le_quad lam hlam1
    have h2 := Real.add_one_le_exp (p * (lam + lam ^ 2))
    nlinarith [hp.1]
  have hb0 : 0 ≤ p * Real.exp lam + (1 - p) := by nlinarith [hp.1, hp.2, Real.exp_pos lam]
  have hpow : (p * Real.exp lam + (1 - p)) ^ k ≤ Real.exp (k * (p * (lam + lam ^ 2))) := by
    rw [Real.exp_nat_mul] at *
    exact pow_le_pow_left₀ hb0 hbase k
  calc binT k ℓ p ≤ Real.exp (-(lam * ℓ)) * (p * Real.exp lam + (1 - p)) ^ k := hstep
    _ ≤ Real.exp (-(lam * ℓ)) * Real.exp (k * (p * (lam + lam ^ 2))) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-(lam * ℓ) + k * (p * (lam + lam ^ 2))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(k * u ^ 2 / 4)) := by
        apply Real.exp_le_exp.mpr
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have : k * p * lam ^ 2 ≤ k * lam ^ 2 := by
          have := mul_le_mul_of_nonneg_left hp.2 (mul_nonneg hk0 (sq_nonneg lam))
          nlinarith
        rw [hlam] at *
        nlinarith

/-- Lower tail: if `ℓ ≤ k p − k u` with `0 < u ≤ 1`, then `Pr[Bin < ℓ] ≤ e^{−k u²/4}`. -/
lemma binT_lower (k ℓ : ℕ) (p u : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 < u) (hu1 : u ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ k * p - k * u) : 1 - Real.exp (-(k * u ^ 2 / 4)) ≤ binT k ℓ p := by
  set lam := u / 2 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : |(-lam)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hlam0]; linarith
  have htot : ∑ S : Finset (Fin k), (∏ c, (if c ∈ S then p else 1 - p)) = 1 := by
    have := mgf_eq k p 0
    simp only [zero_mul, Real.exp_zero, mul_one] at this
    rw [this]
    ring_nf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin k)))
    (fun S => ℓ ≤ S.card) (fun S => ∏ c, (if c ∈ S then p else 1 - p))
  rw [htot] at hsplit
  have hrest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => ¬ ℓ ≤ S.card),
      ∏ c, (if c ∈ S then p else 1 - p) ≤
      ∑ S : Finset (Fin k), (∏ c, (if c ∈ S then p else 1 - p)) *
        Real.exp (-lam * S.card + lam * ℓ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun S _ => ?_
    have hw := weight_nonneg S p hp
    by_cases h : ℓ ≤ S.card
    · rw [if_neg (not_not.mpr h)]
      exact mul_nonneg hw (Real.exp_pos _).le
    · rw [if_pos h]
      have : 1 ≤ Real.exp (-lam * S.card + lam * ℓ) := by
        apply Real.one_le_exp
        have : (S.card : ℝ) ≤ ℓ := by exact_mod_cast (le_of_lt (not_le.mp h))
        nlinarith
      nlinarith
  have hmgf : ∑ S : Finset (Fin k), (∏ c, (if c ∈ S then p else 1 - p)) *
      Real.exp (-lam * S.card + lam * ℓ) =
      Real.exp (lam * ℓ) * (p * Real.exp (-lam) + (1 - p)) ^ k := by
    rw [← mgf_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Real.exp_add]
    ring
  rw [hmgf] at hrest
  have hbase : p * Real.exp (-lam) + (1 - p) ≤ Real.exp (p * (-lam + lam ^ 2)) := by
    have h1 := exp_le_quad (-lam) hlam1
    have h2 := Real.add_one_le_exp (p * (-lam + lam ^ 2))
    nlinarith [hp.1]
  have hb0 : 0 ≤ p * Real.exp (-lam) + (1 - p) := by nlinarith [hp.1, hp.2, Real.exp_pos (-lam)]
  have hpow : (p * Real.exp (-lam) + (1 - p)) ^ k ≤ Real.exp (k * (p * (-lam + lam ^ 2))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hb0 hbase k
  have hfinal : Real.exp (lam * ℓ) * (p * Real.exp (-lam) + (1 - p)) ^ k ≤
      Real.exp (-(k * u ^ 2 / 4)) := by
    calc Real.exp (lam * ℓ) * (p * Real.exp (-lam) + (1 - p)) ^ k
        ≤ Real.exp (lam * ℓ) * Real.exp (k * (p * (-lam + lam ^ 2))) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (lam * ℓ + k * (p * (-lam + lam ^ 2))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(k * u ^ 2 / 4)) := by
          apply Real.exp_le_exp.mpr
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have : k * p * lam ^ 2 ≤ k * lam ^ 2 := by
            have := mul_le_mul_of_nonneg_left hp.2 (mul_nonneg hk0 (sq_nonneg lam))
            nlinarith
          rw [hlam] at *
          nlinarith
  unfold binT
  linarith

end Binom

/-! ## Thresholds (finite form of Proposition 8.2) and the gap of the repetition -/

section Thr
open ParallelQueryAlg

variable {N t d : ℕ}

open Classical in
lemma prX_eq_sum (P : Cube N → Prop) :
    prX P = (∑ x, (if P x then (1 : ℝ) else 0)) / 2 ^ N := by
  unfold prX
  rw [Finset.sum_boole]

open Classical in
lemma prX_mono (P Q : Cube N → Prop) (h : ∀ x, P x → Q x) : prX P ≤ prX Q := by
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx)

lemma prX_le_one (P : Cube N → Prop) : prX P ≤ 1 := by
  classical
  rw [prX_eq_sum]
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_le_one h2]
  calc ∑ x, (if P x then (1 : ℝ) else 0) ≤ ∑ _x : Cube N, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
    _ = 2 ^ N := by simp [Finset.card_univ]

lemma prX_nonneg (P : Cube N → Prop) : 0 ≤ prX P := by
  classical
  unfold prX; positivity

lemma prX_union (P Q R : Cube N → Prop) (h : ∀ x, P x → Q x ∨ R x) :
    prX P ≤ prX Q + prX R := by
  classical
  rw [prX_eq_sum, prX_eq_sum, prX_eq_sum, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hp : P x
  · rcases h x hp with hq | hr
    · simp only [hp, hq, if_true]; split_ifs <;> norm_num
    · simp only [hp, hr, if_true]; split_ifs <;> norm_num
  · simp only [hp, if_false]; split_ifs <;> norm_num

lemma thresholds (f : Cube N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, b - a = ε / 2 ∧
      min (prX (fun x => ε < |f x - EX f|) / 2) (ε / 2) ≤ prX (fun x => f x ≤ a) ∧
      min (prX (fun x => ε < |f x - EX f|) / 2) (ε / 2) ≤ prX (fun x => b ≤ f x) := by
  classical
  set μ := EX f with hμ
  set δ := prX (fun x => ε < |f x - μ|) with hδ
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hunion := prX_union (fun x => ε < |f x - μ|) (fun x => f x < μ - ε) (fun x => μ + ε < f x)
    (fun x hx => by
      rcases lt_abs.mp hx with h | h
      · right; linarith
      · left; linarith)
  have hδ1 : δ ≤ 1 := prX_le_one _
  by_cases hcase : δ / 2 ≤ prX (fun x => f x < μ - ε)
  · refine ⟨μ - ε, μ - ε / 2, by ring, ?_, ?_⟩
    · exact (min_le_left _ _).trans (hcase.trans (prX_mono _ _ fun x hx => le_of_lt hx))
    · by_cases hb : μ - ε / 2 < 0
      · have : prX (fun x => μ - ε / 2 ≤ f x) = 1 := by
          have h1 := prX_le_one (fun x => μ - ε / 2 ≤ f x)
          have h3 : prX (fun x : Cube N => True) ≤ prX (fun x => μ - ε / 2 ≤ f x) :=
            prX_mono _ _ fun x _ => by linarith [(hf x).1]
          have h4 : prX (fun x : Cube N => True) = 1 := by
            rw [prX_eq_sum]; simp [Finset.card_univ]
          linarith
        rw [this]
        exact (min_le_left _ _).trans (by linarith)
      · push Not at hb
        set q := prX (fun x => μ - ε / 2 ≤ f x) with hq
        have hsum : ∑ x, f x ≤ ∑ x, ((if μ - ε / 2 ≤ f x then (1 : ℝ) else 0) +
            (μ - ε / 2) * (1 - if μ - ε / 2 ≤ f x then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x _ => by
            split_ifs with hx
            · simp; exact (hf x).2
            · simp; linarith
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
        have hq' : q = (∑ x, (if μ - ε / 2 ≤ f x then (1 : ℝ) else 0)) / 2 ^ N := prX_eq_sum _
        have hμ' : μ = (∑ x, f x) / 2 ^ N := rfl
        have hcard : (∑ _x : Cube N, (1 : ℝ)) = 2 ^ N := by simp [Finset.card_univ]
        rw [hcard] at hsum
        have key : μ ≤ q + (μ - ε / 2) * (1 - q) := by
          generalize (∑ x, (if μ - ε / 2 ≤ f x then (1 : ℝ) else 0)) = S at hsum hq'
          generalize (∑ x, f x) = F at hsum hμ'
          rw [hq', hμ']
          rw [hμ'] at hsum
          rw [div_le_iff₀ h2]
          have e : (S / 2 ^ N + (F / 2 ^ N - ε / 2) * (1 - S / 2 ^ N)) * 2 ^ N =
              S + (F / 2 ^ N - ε / 2) * (2 ^ N - S) := by
            field_simp
          rw [e]
          exact hsum
        have hq0 : 0 ≤ q := prX_nonneg _
        have hq1 : q ≤ 1 := prX_le_one _
        have : ε / 2 ≤ q := by nlinarith
        exact (min_le_right _ _).trans this
  · push Not at hcase
    have hcase2 : δ / 2 ≤ prX (fun x => μ + ε < f x) := by linarith
    refine ⟨μ + ε / 2, μ + ε, by ring, ?_, ?_⟩
    · by_cases ha : 1 < μ + ε / 2
      · have : prX (fun x => f x ≤ μ + ε / 2) = 1 := by
          have h1 := prX_le_one (fun x => f x ≤ μ + ε / 2)
          have h3 : prX (fun x : Cube N => True) ≤ prX (fun x => f x ≤ μ + ε / 2) :=
            prX_mono _ _ fun x _ => by linarith [(hf x).2]
          have h4 : prX (fun x : Cube N => True) = 1 := by
            rw [prX_eq_sum]; simp [Finset.card_univ]
          linarith
        rw [this]
        exact (min_le_left _ _).trans (by linarith)
      · push Not at ha
        set q := prX (fun x => f x ≤ μ + ε / 2) with hq
        have hsum : ∑ x, (1 - f x) ≤ ∑ x, ((if f x ≤ μ + ε / 2 then (1 : ℝ) else 0) +
            (1 - (μ + ε / 2)) * (1 - if f x ≤ μ + ε / 2 then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x _ => by
            split_ifs with hx
            · simp; exact (hf x).1
            · simp; linarith
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib] at hsum
        have hq' : q = (∑ x, (if f x ≤ μ + ε / 2 then (1 : ℝ) else 0)) / 2 ^ N := prX_eq_sum _
        have hμ' : μ = (∑ x, f x) / 2 ^ N := rfl
        have hcard : (∑ _x : Cube N, (1 : ℝ)) = 2 ^ N := by simp [Finset.card_univ]
        rw [hcard] at hsum
        have key : 1 - μ ≤ q + (1 - (μ + ε / 2)) * (1 - q) := by
          generalize (∑ x, (if f x ≤ μ + ε / 2 then (1 : ℝ) else 0)) = S at hsum hq'
          generalize (∑ x, f x) = F at hsum hμ'
          rw [hq', hμ']
          rw [hμ'] at hsum
          have e1 : 1 - F / 2 ^ N = (2 ^ N - F) / 2 ^ N := by field_simp
          rw [e1, div_le_iff₀ h2]
          have e : (S / 2 ^ N + (1 - (F / 2 ^ N + ε / 2)) * (1 - S / 2 ^ N)) * 2 ^ N =
              S + (1 - (F / 2 ^ N + ε / 2)) * (2 ^ N - S) := by
            field_simp
          rw [e]
          exact hsum
        have hq0 : 0 ≤ q := prX_nonneg _
        have hq1 : q ≤ 1 := prX_le_one _
        have : ε / 2 ≤ q := by nlinarith
        exact (min_le_right _ _).trans this
    · exact (min_le_left _ _).trans (hcase2.trans (prX_mono _ _ fun x hx => le_of_lt hx))

end Thr

section Gap
open ParallelQueryAlg

variable {N t d : ℕ}

lemma acc_bounds (A : ParallelQueryAlg N t d) (x : Cube N) : 0 ≤ A.acc x ∧ A.acc x ≤ 1 := by
  unfold acc
  refine ⟨sq_nonneg _, ?_⟩
  have h1 := A.M0_contr (A.finalState x)
  rw [norm_finalState] at h1
  have h0 := norm_nonneg (A.M0 (A.finalState x))
  nlinarith

lemma binT_zero (k : ℕ) (p : ℝ) : binT k 0 p = 1 := by
  unfold binT
  rw [Finset.filter_true_of_mem (fun S _ => Nat.zero_le _)]
  have := mgf_eq k p 0
  simp only [zero_mul, Real.exp_zero, mul_one] at this
  rw [this]
  ring_nf

lemma amp_gap (A : ParallelQueryAlg N t d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ)
    (hk : 512 / ε ^ 2 ≤ k) :
    ∃ ℓ : ℕ, min (A.devProbGt ε / 2) (ε / 2) ≤ (amp A k ℓ).deltaAR := by
  obtain ⟨a, b, hab, ha, hb⟩ := thresholds A.acc (acc_bounds A) ε hε
  have hε2 : 0 < ε ^ 2 := by positivity
  have hkε : 512 ≤ (k : ℝ) * ε ^ 2 := by
    have := (div_le_iff₀ hε2).mp hk
    linarith
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hkε1 : 8 ≤ (k : ℝ) * ε := by nlinarith
  have hexp : Real.exp (-((k : ℝ) * (ε / 8) ^ 2 / 4)) ≤ 1 / 3 := by
    have h1 : Real.exp (-((k : ℝ) * (ε / 8) ^ 2 / 4)) ≤ Real.exp (-2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h3 : Real.exp (-2) = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
    rw [h3] at h1
    have h4 : 1 / Real.exp 2 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  set ℓ : ℕ := ⌈(k : ℝ) * ((a + b) / 2)⌉₊ with hℓ
  refine ⟨ℓ, ?_⟩
  have hAcc : ∀ x, b ≤ A.acc x → 2 / 3 ≤ (amp A k ℓ).acc x := by
    intro x hx
    rw [amp_acc A k ℓ hk1]
    by_cases hℓ0 : ℓ = 0
    · rw [hℓ0, binT_zero]; norm_num
    · have hpos : 0 < (k : ℝ) * ((a + b) / 2) := by
        by_contra hc
        push Not at hc
        exact hℓ0 (Nat.ceil_eq_zero.mpr hc)
      have hlt := Nat.ceil_lt_add_one hpos.le
      have hcond : (ℓ : ℝ) ≤ k * A.acc x - k * (ε / 8) := by
        rw [hℓ]
        have : (k : ℝ) * ((a + b) / 2) + 1 ≤ k * A.acc x - k * (ε / 8) := by
          have hb' : b = (a + b) / 2 + ε / 4 := by linarith
          nlinarith
        linarith
      have := binT_lower k ℓ (A.acc x) (ε / 8) (acc_bounds A x) (by positivity) (by linarith) hcond
      linarith
  have hRej : ∀ x, A.acc x ≤ a → (amp A k ℓ).acc x ≤ 1 / 3 := by
    intro x hx
    rw [amp_acc A k ℓ hk1]
    have hcond : (k : ℝ) * A.acc x + k * (ε / 8) ≤ ℓ := by
      have h1 : (k : ℝ) * ((a + b) / 2) ≤ ℓ := Nat.le_ceil _
      have ha' : (a + b) / 2 = a + ε / 4 := by linarith
      have h2 : (k : ℝ) * A.acc x ≤ k * a := mul_le_mul_of_nonneg_left hx hk0
      have h3 : (k : ℝ) * (ε / 8) ≤ k * (ε / 4) := by nlinarith
      rw [ha'] at h1
      nlinarith
    have := binT_upper k ℓ (A.acc x) (ε / 8) (acc_bounds A x) (by positivity) (by linarith) hcond
    linarith
  unfold deltaAR prSet AccSet RejSet
  apply le_min
  · exact hb.trans (prX_mono _ _ fun x hx => hAcc x hx)
  · exact ha.trans (prX_mono _ _ fun x hx => hRej x hx)

end Gap

/-! ## Low-weight algorithms with `δ = 0` -/

section Low
open ParallelQueryAlg

/-- One register in `|i⟩|0⟩` with a uniformly random index `i`. -/
noncomputable def phi1 (N : ℕ) : RegBasis N → ℂ :=
  fun r => if r.2 = false then ((Real.sqrt (N : ℝ))⁻¹ : ℝ) else 0

lemma phi1_sq (N : ℕ) (r : RegBasis N) :
    ‖phi1 N r‖ ^ 2 = if r.2 = false then (N : ℝ)⁻¹ else 0 := by
  unfold phi1
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  · simp

lemma sum_phi1_sq (N : ℕ) (hN : 1 ≤ N) : ∑ r : RegBasis N, ‖phi1 N r‖ ^ 2 = 1 := by
  simp only [phi1_sq]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true]
  simp only [Bool.true_eq_false, if_false, add_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  field_simp
  ring

lemma sum_phi1_sq_idx (N : ℕ) (i : Fin N) :
    ∑ r : RegBasis N, (if r.1 = i then (1 : ℝ) else 0) * ‖phi1 N r‖ ^ 2 = (N : ℝ)⁻¹ := by
  simp only [phi1_sq]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp

/-- The state `⊗_j φ` on `t` registers (trivial ancilla). -/
noncomputable def lowInit (N t : ℕ) : QState N t 1 :=
  WithLp.toLp 2 (fun b => ∏ j, phi1 N (b.1 j))

lemma lowInit_sq_sum (N t : ℕ) (g : (Fin t → RegBasis N) → ℝ) :
    ∑ b : QBasis N t 1, g b.1 = ∑ u : Fin t → RegBasis N, g u := by
  rw [Fintype.sum_prod_type]
  simp

lemma norm_lowInit (N t : ℕ) (hN : 1 ≤ N) : ‖lowInit N t‖ = 1 := by
  have h : ‖lowInit N t‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [lowInit, PiLp.toLp_apply, norm_prod, ← Finset.prod_pow]
    rw [lowInit_sq_sum N t (fun u => ∏ j, ‖phi1 N (u j)‖ ^ 2)]
    rw [← Fintype.prod_sum (fun (_ : Fin t) r => ‖phi1 N r‖ ^ 2)]
    simp [sum_phi1_sq N hN]
  have h0 := norm_nonneg (lowInit N t)
  nlinarith

lemma oracle_lowInit (N t : ℕ) (x : Cube N) : oracle x (lowInit N t) = lowInit N t := by
  ext b
  simp only [oracle, lowInit, PiLp.toLp_apply]
  by_cases h : ∀ j, (b.1 j).2 = false
  · have : phase x b = 1 := by
      unfold phase
      refine Finset.prod_eq_one fun j _ => ?_
      simp [h j]
    rw [this, one_mul]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have : ∏ j, phi1 N (b.1 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [phi1, hj])
    rw [this, mul_zero]

/-- The algorithm that queries a uniformly random index with bit `0` in every round and
accepts with probability `1/2`. -/
noncomputable def lowAlg (N t d : ℕ) (hN : 1 ≤ N) : ParallelQueryAlg N t d where
  anc := 1
  init := lowInit N t
  init_norm := norm_lowInit N t hN
  U := fun _ => LinearIsometryEquiv.refl ℂ _
  M0 := ((Real.sqrt (1 / 2) : ℝ) : ℂ) • LinearMap.id
  M0_contr := fun v => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : |Real.sqrt (1 / 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_le_one]
      norm_num
    exact mul_le_of_le_one_left (norm_nonneg v) h1

lemma lowAlg_preAux (N t d : ℕ) (hN : 1 ≤ N) (x : Cube N) :
    ∀ (j : ℕ) (h : j < d), (lowAlg N t d hN).preAux x j h = lowInit N t
  | 0, h => rfl
  | j + 1, h => by
      simp only [preAux]
      rw [lowAlg_preAux N t d hN x j (Nat.lt_of_succ_lt h)]
      exact oracle_lowInit N t x

lemma lowAlg_acc (N t d : ℕ) (hN : 1 ≤ N) (x : Cube N) : (lowAlg N t d hN).acc x = 1 / 2 := by
  have hfin : (lowAlg N t d hN).finalState x = lowInit N t := by
    unfold finalState
    split_ifs with h
    · unfold psi
      rw [dif_pos ⟨h, le_refl d⟩, lowAlg_preAux]
      exact oracle_lowInit N t x
    · rfl
  unfold acc
  rw [hfin]
  show ‖((Real.sqrt (1 / 2) : ℝ) : ℂ) • lowInit N t‖ ^ 2 = 1 / 2
  rw [norm_smul, norm_lowInit N t hN, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs,
    Real.sq_sqrt (by norm_num)]

lemma lowAlg_deltaAR (N t d : ℕ) (hN : 1 ≤ N) : (lowAlg N t d hN).deltaAR = 0 := by
  unfold deltaAR prSet AccSet RejSet
  have h1 : prX (fun x => x ∈ {x | (2 / 3 : ℝ) ≤ (lowAlg N t d hN).acc x}) = 0 := by
    classical
    unfold prX
    rw [Finset.filter_false_of_mem]
    · simp
    · intro x _
      simp only [Set.mem_setOf_eq, lowAlg_acc]
      norm_num
  rw [h1]
  exact min_eq_left (prX_nonneg _)

lemma lowAlg_w_le (N t d : ℕ) (hN : 1 ≤ N) (i : Fin N) (r : ℕ) (x : Cube N) :
    (lowAlg N t d hN).w i r x ≤ t / N := by
  unfold w
  by_cases hr : 1 ≤ r ∧ r ≤ d
  · have hψ : (lowAlg N t d hN).psi r x = lowInit N t := by
      unfold psi
      rw [dif_pos hr, lowAlg_preAux]
    rw [hψ]
    simp only [lowInit, PiLp.toLp_apply, norm_prod, ← Finset.prod_pow]
    rw [Finset.sum_filter]
    have hstep : ∀ b : QBasis N t 1, (if i ∈ qset b then ∏ j, ‖phi1 N (b.1 j)‖ ^ 2 else 0) ≤
        ∑ j, (if (b.1 j).1 = i then ∏ j', ‖phi1 N (b.1 j')‖ ^ 2 else 0) := by
      intro b
      split_ifs with hq
      · obtain ⟨j, hj⟩ : ∃ j, (b.1 j).1 = i := by
          simp only [qset, Finset.mem_image, Finset.mem_univ, true_and] at hq
          exact hq
        have hnn : ∀ j'' ∈ Finset.univ, 0 ≤ (if (b.1 j'').1 = i then
            ∏ j', ‖phi1 N (b.1 j')‖ ^ 2 else 0) := fun j'' _ => by
          split_ifs
          · exact Finset.prod_nonneg fun _ _ => sq_nonneg _
          · exact le_refl 0
        have := Finset.single_le_sum hnn (Finset.mem_univ j)
        simpa [hj] using this
      · exact Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact Finset.prod_nonneg fun _ _ => sq_nonneg _
          · exact le_refl 0
    calc ∑ b : QBasis N t 1, (if i ∈ qset b then ∏ j, ‖phi1 N (b.1 j)‖ ^ 2 else 0)
        ≤ ∑ b : QBasis N t 1, ∑ j, (if (b.1 j).1 = i then ∏ j', ‖phi1 N (b.1 j')‖ ^ 2 else 0) :=
          Finset.sum_le_sum fun b _ => hstep b
      _ = ∑ j, ∑ u : Fin t → RegBasis N,
            (if (u j).1 = i then ∏ j', ‖phi1 N (u j')‖ ^ 2 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact lowInit_sq_sum N t (fun u => if (u j).1 = i then ∏ j', ‖phi1 N (u j')‖ ^ 2 else 0)
      _ = ∑ _j : Fin t, (N : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [prod_indicator j (fun r : RegBasis N => r.1 = i) (fun r => ‖phi1 N r‖ ^ 2)]
          rw [← Fintype.prod_sum (fun j' r => (if j' = j then (if r.1 = i then 1 else 0) else 1) *
            ‖phi1 N r‖ ^ 2)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [if_true]
          rw [sum_phi1_sq_idx]
          have : ∏ j' ∈ Finset.univ.erase j, ∑ r : RegBasis N,
              (if j' = j then (if r.1 = i then (1 : ℝ) else 0) else 1) * ‖phi1 N r‖ ^ 2 = 1 := by
            refine Finset.prod_eq_one fun j' hj' => ?_
            have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
            simp only [hne, if_false, one_mul]
            exact sum_phi1_sq N hN
          rw [this, mul_one]
      _ = t / N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  · have hψ : (lowAlg N t d hN).psi r x = 0 := by
      unfold psi
      rw [dif_neg hr]
    rw [hψ]
    simp only [PiLp.zero_apply, norm_zero]
    have : (0 : ℝ) ≤ t / N := by positivity
    simpa using this

lemma lowAlg_EW_le (N t d : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    (lowAlg N t d hN).EW i ≤ d * t / N := by
  unfold EW EX W
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_le_iff₀ h2]
  calc ∑ x, ∑ r ∈ Finset.Icc 1 d, (lowAlg N t d hN).w i r x
      ≤ ∑ _x : Cube N, ∑ _r ∈ Finset.Icc 1 d, (t / N : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun r _ => lowAlg_w_le N t d hN i r x
    _ = d * t / N * 2 ^ N := by
        simp [Finset.card_univ]
        ring

end Low

/-! ## Assembly -/

section Final
open ParallelQueryAlg

variable {N t d : ℕ}

lemma EW_nonneg (A : ParallelQueryAlg N t d) (i : Fin N) : 0 ≤ A.EW i := by
  unfold EW EX W w
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg _

lemma N_pos (A : ParallelQueryAlg N t d) (ht : 1 ≤ t) : 1 ≤ N := by
  by_contra h
  push Not at h
  have hN0 : N = 0 := by omega
  subst hN0
  have hE : IsEmpty (QBasis 0 t A.anc) := ⟨fun b => Fin.elim0 (b.1 ⟨0, ht⟩).1⟩
  have h1 := A.init_norm
  have h2 : ‖A.init‖ ^ 2 = 0 := by
    rw [norm_sq_eq]
    exact Finset.sum_eq_zero (fun b _ => (hE.false b).elim)
  rw [h1] at h2
  norm_num at h2

lemma EX_acc_bounds (A : ParallelQueryAlg N t d) : 0 ≤ EX A.acc ∧ EX A.acc ≤ 1 := by
  unfold EX
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (acc_bounds A x).1) h2.le, ?_⟩
  rw [div_le_one h2]
  calc ∑ x, A.acc x ≤ ∑ _x : Cube N, (1 : ℝ) := Finset.sum_le_sum fun x _ => (acc_bounds A x).2
    _ = 2 ^ N := by simp [Finset.card_univ]

lemma devProbGt_eq_zero (A : ParallelQueryAlg N t d) (ε : ℝ) (hε : 1 < ε) : A.devProbGt ε = 0 := by
  classical
  unfold devProbGt prX
  rw [Finset.filter_false_of_mem]
  · simp
  · intro x _
    have hx := acc_bounds A x
    have hE := EX_acc_bounds A
    rw [not_lt, abs_le]
    constructor <;> linarith [hx.1, hx.2, hE.1, hE.2]

lemma eta_zero_nonpos (η : ℕ → ℕ → ℝ → ℝ)
    (hyp : ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d → ∀ A : ParallelQueryAlg N t d, ∃ i : Fin N,
      η d t A.deltaAR ≤ A.EW i)
    (d t' : ℕ) (hd : 1 ≤ d) (ht' : 1 ≤ t') : η d t' 0 ≤ 0 := by
  by_contra h
  push Not at h
  set N' : ℕ := ⌈((d : ℝ) * t') / η d t' 0⌉₊ + 1 with hN'def
  have hN' : 1 ≤ N' := Nat.le_add_left 1 _
  obtain ⟨i, hi⟩ := hyp N' t' d ht' hd (lowAlg N' t' d hN')
  rw [lowAlg_deltaAR] at hi
  have h1 := lowAlg_EW_le N' t' d hN' i
  have h2 : ((d : ℝ) * t') / η d t' 0 < N' := by
    have := Nat.le_ceil (((d : ℝ) * t') / η d t' 0)
    rw [hN'def]
    push_cast
    linarith
  have hNpos : (0 : ℝ) < N' := by exact_mod_cast hN'
  have h3 : ((d : ℝ) * t') / N' < η d t' 0 := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ h] at h2
    linarith
  linarith

end Final

end C81

open C81 in
/-- **Claim 8.1** (bounding small deviations; arXiv:2608.19158v1, p. 31; corrected). If, for a
function `η(d, t, δ)` nondecreasing in `δ`, every `t`-parallel `d`-round algorithm has a coordinate
with `E_x[W_i(x)] ≥ η(d, t, δ)`, `δ = min{Pr[Acc_f], Pr[Rej_f]}`, then for every `ε > 0` every such
algorithm has a coordinate with
`E_x[W_i(x)] ≥ (ε²/C₂) · η(d, ⌈C₁/ε²⌉ t, min{δ'/2, ε/2})`, `δ' = Pr_x[|f(x) − E f| > ε]`. -/
theorem solution : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ η : ℕ → ℕ → ℝ → ℝ, (∀ d t, Monotone (η d t)) →
    (∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d → ∀ A : ParallelQueryAlg N t d, ∃ i : Fin N, η d t A.deltaAR ≤ A.EW i) →
    ∀ ε : ℝ, 0 < ε → ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d → ∀ A : ParallelQueryAlg N t d, ∃ i : Fin N,
      ε ^ 2 / C₂ * η d (⌈C₁ / ε ^ 2⌉₊ * t) (min (A.devProbGt ε / 2) (ε / 2)) ≤ A.EW i := by
  refine ⟨512, 513, by norm_num, by norm_num, ?_⟩
  intro η hmono hyp ε hε N t d ht hd A
  have hN := C81.N_pos A ht
  have hε2 : 0 < ε ^ 2 := by positivity
  set k : ℕ := ⌈(512 : ℝ) / ε ^ 2⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hkt : 1 ≤ k * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  by_cases hη : η d (k * t) (min (A.devProbGt ε / 2) (ε / 2)) ≤ 0
  · refine ⟨⟨0, hN⟩, ?_⟩
    have h0 := C81.EW_nonneg A ⟨0, hN⟩
    have : ε ^ 2 / 513 * η d (k * t) (min (A.devProbGt ε / 2) (ε / 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hη
    linarith
  · push Not at hη
    by_cases hε1 : ε ≤ 1
    · have hkb : (512 : ℝ) / ε ^ 2 ≤ k := Nat.le_ceil _
      obtain ⟨ℓ, hℓ⟩ := C81.amp_gap A ε hε hε1 k hkb
      obtain ⟨i, hi⟩ := hyp N (k * t) d hkt hd (C81.amp A k ℓ)
      have h1 := hmono d (k * t) hℓ
      have h2 : (C81.amp A k ℓ).EW i ≤ k * A.EW i :=
        C81.ampWith_EW_le A k hk1 (C81.M0thr A k ℓ) (C81.M0thr_contr A k ℓ) i
      have h3 := C81.EW_nonneg A i
      refine ⟨i, ?_⟩
      have hk2 : (k : ℝ) < 512 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hε21 : ε ^ 2 ≤ 1 := by nlinarith
      have hk3 : (k : ℝ) * ε ^ 2 ≤ 513 := by
        have e : (512 / ε ^ 2 + 1) * ε ^ 2 = 512 + ε ^ 2 := by field_simp
        have := mul_le_mul_of_nonneg_right hk2.le hε2.le
        linarith
      have h4 : η d (k * t) (min (A.devProbGt ε / 2) (ε / 2)) ≤ k * A.EW i :=
        h1.trans (hi.trans h2)
      calc ε ^ 2 / 513 * η d (k * t) (min (A.devProbGt ε / 2) (ε / 2))
          ≤ ε ^ 2 / 513 * (k * A.EW i) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (k * ε ^ 2 / 513) * A.EW i := by ring
        _ ≤ 1 * A.EW i :=
            mul_le_mul_of_nonneg_right (by rw [div_le_one (by norm_num)]; linarith) h3
        _ = A.EW i := one_mul _
    · push Not at hε1
      exfalso
      have h0 : A.devProbGt ε = 0 := C81.devProbGt_eq_zero A ε hε1
      rw [h0] at hη
      have hm : min ((0 : ℝ) / 2) (ε / 2) = 0 := by
        rw [zero_div]
        exact min_eq_left (by positivity)
      rw [hm] at hη
      have := C81.eta_zero_nonpos η hyp d (k * t) hd hkt
      linarith
