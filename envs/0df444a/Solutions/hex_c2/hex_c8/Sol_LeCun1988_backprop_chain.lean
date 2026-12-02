-- Prove2me | solution 1 for LeCun1988.backprop_chain
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:04:54.557968+00:00
-- url     : https://prove2.me/submissions/37b3bbeb-e944-4607-a202-302cc1c595dd

import Mathlib
import Definitions.hex_56.hex_82.Def_LeCun1988_Defs

namespace LeCunLib
open LeCun1988

variable {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem forward_update_le (F : ℕ → E → Θ → E) (x0 : E) (W : ℕ → Θ) (k : ℕ) (v : Θ) :
    ∀ j, j ≤ k → forward F x0 (Function.update W k v) j = forward F x0 W j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [forward]
    rw [ih (by omega), Function.update_of_ne (by omega)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem forward_update_succ (F : ℕ → E → Θ → E) (x0 : E) (W : ℕ → Θ) (k : ℕ) (v : Θ) :
    forward F x0 (Function.update W k v) (k + 1) = F k (forward F x0 W k) v := by
  simp only [forward]
  rw [forward_update_le F x0 W k v k le_rfl, Function.update_self]

/-- **Back-propagation computes the gradient** (LeCun 1988, §2.2): along the forward
trajectory, with the multipliers `B` solving the backward equations, the derivative of the
loss `C(X(N))` with respect to the weights `W(k)` of layer `k` is `-B(k+1) ∘ ∂F_k/∂W`. -/
theorem hasFDerivAt_loss {F : ℕ → E → Θ → E} {x0 : E} {W : ℕ → Θ} {C : E → ℝ} {N k : ℕ}
    (hk : k < N) {DX : ℕ → E →L[ℝ] E} {DW : Θ →L[ℝ] E} {g : E →L[ℝ] ℝ}
    (hDX : ∀ j, k < j → j < N → HasFDerivAt (fun x => F j x (W j)) (DX j) (forward F x0 W j))
    (hDW : HasFDerivAt (fun w => F k (forward F x0 W k) w) DW (W k))
    (hC : HasFDerivAt C g (forward F x0 W N))
    {B : ℕ → E →L[ℝ] ℝ} (hBN : B N = -g)
    (hB : ∀ j, k < j → j < N → B j = (B (j + 1)).comp (DX j)) :
    HasFDerivAt (fun v => C (forward F x0 (Function.update W k v) N))
      (-((B (k + 1)).comp DW)) (W k) := by
  -- derivatives of the later layers with respect to `W(k)`
  let M : ℕ → Θ →L[ℝ] E := fun m => Nat.rec DW (fun m Mm => (DX (k + 1 + m)).comp Mm) m
  have hM : ∀ m, k + 1 + m ≤ N →
      HasFDerivAt (fun v => forward F x0 (Function.update W k v) (k + 1 + m)) (M m) (W k) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [add_zero]
      have : (fun v => forward F x0 (Function.update W k v) (k + 1)) =
          fun v => F k (forward F x0 W k) v := by
        funext v; exact forward_update_succ F x0 W k v
      rw [this]; exact hDW
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hval : forward F x0 (Function.update W k (W k)) (k + 1 + m) =
          forward F x0 W (k + 1 + m) := by rw [Function.update_eq_self]
      have h2 := hDX (k + 1 + m) (by omega) (by omega)
      rw [← hval] at h2
      have hc := h2.comp (W k) h1
      have : (fun v => forward F x0 (Function.update W k v) (k + 1 + (m + 1))) =
          (fun x => F (k + 1 + m) x (W (k + 1 + m))) ∘
            (fun v => forward F x0 (Function.update W k v) (k + 1 + m)) := by
        funext v
        rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by ring]
        show F (k + 1 + m) (forward F x0 (Function.update W k v) (k + 1 + m))
          (Function.update W k v (k + 1 + m)) = _
        rw [Function.update_of_ne (show k + 1 + m ≠ k by omega)]
        rfl
      rw [this]; exact hc
  -- the multipliers telescope
  have hT : ∀ m, k + 1 + m ≤ N → -((B (k + 1)).comp DW) = -((B (k + 1 + m)).comp (M m)) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [ih (by omega), hB (k + 1 + m) (by omega) (by omega)]
      simp only [M, show k + 1 + m + 1 = k + 1 + (m + 1) by ring]
      rfl
  obtain ⟨m, hm⟩ : ∃ m, N = k + 1 + m := ⟨N - (k + 1), by omega⟩
  have hd := hM m (by omega)
  have hval : forward F x0 (Function.update W k (W k)) N = forward F x0 W N := by
    rw [Function.update_eq_self]
  rw [← hval] at hC
  subst hm
  have := hC.comp (W k) hd
  have e : -((-g).comp (M m)) = g.comp (M m) := by ext; simp
  rw [hT m le_rfl, hBN, e]
  exact this

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Partial derivative of one constraint term in the state `X(j)`. -/
theorem term_hasFDerivAt_X {F : ℕ → E → Θ → E} {X : ℕ → E} {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ}
    {j : ℕ} {DXj : E →L[ℝ] E} (hDX : HasFDerivAt (fun x => F j x (W j)) DXj (X j)) (k : ℕ) :
    HasFDerivAt (fun x => B (k + 1) (Function.update X j x (k + 1) -
        F k (Function.update X j x k) (W k)))
      ((if k + 1 = j then B (k + 1) else 0) + (if k = j then -((B (k + 1)).comp DXj) else 0))
      (X j) := by
  by_cases h1 : k + 1 = j
  · have h2 : k ≠ j := by omega
    subst h1
    simp only [if_true, if_neg h2, add_zero, Function.update_self, Function.update_of_ne h2]
    have h3 := (B (k + 1)).hasFDerivAt.comp (X (k + 1))
      ((hasFDerivAt_id (𝕜 := ℝ) (X (k + 1))).sub_const (F k (X k) (W k)))
    exact h3.congr_fderiv (by ext; simp)
  · by_cases h2 : k = j
    · subst h2
      simp only [if_neg h1, if_true, zero_add, Function.update_self,
        Function.update_of_ne (show k + 1 ≠ k by omega)]
      have h3 := (B (k + 1)).hasFDerivAt.comp (X k) ((hasFDerivAt_const (X (k + 1)) (X k)).sub hDX)
      exact h3.congr_fderiv (by ext; simp)
    · simp only [if_neg h1, if_neg h2, add_zero, Function.update_of_ne h1,
        Function.update_of_ne h2]
      exact hasFDerivAt_const _ _

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Second condition, hidden layers** (LeCun §2.2.2): for `1 ≤ j < N`,
`∂L/∂X(j) = B(j) - B(j+1) ∘ ∂F_j/∂X`. -/
theorem lagrangian_hasFDerivAt_X {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) {DXj : E →L[ℝ] E}
    (hDX : HasFDerivAt (fun x => F j x (W j)) DXj (X j)) :
    HasFDerivAt (fun x => lagrangian C F N (Function.update X j x) W B)
      (B j - (B (j + 1)).comp DXj) (X j) := by
  unfold lagrangian
  have hsum := HasFDerivAt.fun_sum (u := Finset.range N)
    (fun k _ => term_hasFDerivAt_X (B := B) hDX k)
  have hC : HasFDerivAt (fun x => C (Function.update X j x N)) (0 : E →L[ℝ] ℝ) (X j) := by
    simp only [Function.update_of_ne (show N ≠ j by omega)]
    exact hasFDerivAt_const _ _
  have e1 : ∑ k ∈ Finset.range N, (if k + 1 = j then B (k + 1) else 0) = B j := by
    rw [Finset.sum_eq_single (j - 1)]
    · rw [if_pos (by omega), show j - 1 + 1 = j by omega]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have e2 : ∑ k ∈ Finset.range N, (if k = j then -((B (k + 1)).comp DXj) else 0) =
      -((B (j + 1)).comp DXj) := by
    rw [Finset.sum_ite_eq' (Finset.range N) j, if_pos (Finset.mem_range.2 hjN)]
  refine (hC.add hsum).congr_fderiv ?_
  rw [zero_add, Finset.sum_add_distrib, e1, e2, sub_eq_add_neg]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- A constraint term not containing `X(j)` as its middle argument. -/
theorem term_hasFDerivAt_X_ne {F : ℕ → E → Θ → E} {X : ℕ → E} {W : ℕ → Θ}
    {B : ℕ → E →L[ℝ] ℝ} {j k : ℕ} (hkj : k ≠ j) :
    HasFDerivAt (fun x => B (k + 1) (Function.update X j x (k + 1) -
        F k (Function.update X j x k) (W k)))
      (if k + 1 = j then B (k + 1) else 0) (X j) := by
  by_cases h1 : k + 1 = j
  · subst h1
    simp only [if_true, Function.update_self, Function.update_of_ne hkj]
    have h3 := (B (k + 1)).hasFDerivAt.comp (X (k + 1))
      ((hasFDerivAt_id (𝕜 := ℝ) (X (k + 1))).sub_const (F k (X k) (W k)))
    exact h3.congr_fderiv (by ext; simp)
  · simp only [if_neg h1, Function.update_of_ne h1, Function.update_of_ne hkj]
    exact hasFDerivAt_const _ _

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Second condition, output layer** (LeCun §2.2.2): `∂L/∂X(N) = C'(X(N)) + B(N)`. -/
theorem lagrangian_hasFDerivAt_XN {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} (hN : 1 ≤ N) {g : E →L[ℝ] ℝ} (hC : HasFDerivAt C g (X N)) :
    HasFDerivAt (fun x => lagrangian C F N (Function.update X N x) W B) (g + B N) (X N) := by
  unfold lagrangian
  have hsum := HasFDerivAt.fun_sum (u := Finset.range N)
    (fun k hk => term_hasFDerivAt_X_ne (F := F) (X := X) (W := W) (B := B) (j := N) (k := k)
      (by have := Finset.mem_range.1 hk; omega))
  have hC' : HasFDerivAt (fun x => C (Function.update X N x N)) g (X N) := by
    simp only [Function.update_self]; exact hC
  refine (hC'.add hsum).congr_fderiv ?_
  congr 1
  rw [Finset.sum_eq_single (N - 1)]
  · rw [if_pos (by omega), show N - 1 + 1 = N by omega]
  · intro b hb hbN; rw [if_neg (by have := Finset.mem_range.1 hb; omega)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **Third condition** (LeCun §2.2.3): `∂L/∂W(k) = -B(k+1) ∘ ∂F_k/∂W`. -/
theorem lagrangian_hasFDerivAt_W {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} {k : ℕ} (hk : k < N) {DW : Θ →L[ℝ] E}
    (hDW : HasFDerivAt (fun w => F k (X k) w) DW (W k)) :
    HasFDerivAt (fun w => lagrangian C F N X (Function.update W k w) B)
      (-((B (k + 1)).comp DW)) (W k) := by
  unfold lagrangian
  have hterm : ∀ i ∈ Finset.range N, HasFDerivAt
      (fun w => B (i + 1) (X (i + 1) - F i (X i) (Function.update W k w i)))
      (if i = k then -((B (k + 1)).comp DW) else 0) (W k) := by
    intro i _
    by_cases hi : i = k
    · subst hi
      simp only [if_true, Function.update_self]
      have h3 := (B (i + 1)).hasFDerivAt.comp (W i) ((hasFDerivAt_const (X (i + 1)) (W i)).sub hDW)
      exact h3.congr_fderiv (by ext; simp)
    · simp only [if_neg hi, Function.update_of_ne hi]
      exact hasFDerivAt_const _ _
  have hsum := HasFDerivAt.fun_sum hterm
  refine ((hasFDerivAt_const (C (X N)) (W k)).add hsum).congr_fderiv ?_
  rw [zero_add, Finset.sum_ite_eq' (Finset.range N) k, if_pos (Finset.mem_range.2 hk)]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **First condition** (LeCun §2.2.1): `∂L/∂B(k+1)` is evaluation at the constraint residual
`X(k+1) - F_k(X(k), W(k))`. -/
theorem lagrangian_hasFDerivAt_B {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} {k : ℕ} (hk : k < N) :
    HasFDerivAt (fun b => lagrangian C F N X W (Function.update B (k + 1) b))
      (ContinuousLinearMap.apply ℝ ℝ (X (k + 1) - F k (X k) (W k))) (B (k + 1)) := by
  unfold lagrangian
  have hterm : ∀ i ∈ Finset.range N, HasFDerivAt
      (fun b : E →L[ℝ] ℝ => Function.update B (k + 1) b (i + 1) (X (i + 1) - F i (X i) (W i)))
      (if i = k then ContinuousLinearMap.apply ℝ ℝ (X (k + 1) - F k (X k) (W k)) else 0)
      (B (k + 1)) := by
    intro i _
    by_cases hi : i = k
    · subst hi
      simp only [if_true, Function.update_self]
      exact (ContinuousLinearMap.apply ℝ ℝ (X (i + 1) - F i (X i) (W i))).hasFDerivAt
    · simp only [if_neg hi, Function.update_of_ne (show i + 1 ≠ k + 1 by omega)]
      exact hasFDerivAt_const _ _
  have hsum := HasFDerivAt.fun_sum hterm
  refine ((hasFDerivAt_const (C (X N)) (B (k + 1))).add hsum).congr_fderiv ?_
  rw [zero_add, Finset.sum_ite_eq' (Finset.range N) k, if_pos (Finset.mem_range.2 hk)]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **The first condition is the forward pass** (LeCun §2.2.1): all `∂L/∂B(k+1)` vanish iff
`X` is the forward trajectory from `X(0)` on `[0, N]`. -/
theorem first_condition_iff {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E} {W : ℕ → Θ} :
    (∀ k < N, ContinuousLinearMap.apply ℝ ℝ (X (k + 1) - F k (X k) (W k)) = 0) ↔
      ∀ j ≤ N, X j = forward F (X 0) W j := by
  constructor
  · intro h j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hres : X (j + 1) - F j (X j) (W j) = 0 := by
        by_contra hne
        obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
        exact hφ (by simpa using congrArg (fun T => T φ) (h j (by omega)))
      rw [sub_eq_zero] at hres
      rw [hres, ih (by omega)]; rfl
  · intro h k hk
    rw [h (k + 1) (by omega), h k (by omega)]
    ext φ
    simp [forward]

/-- **LeCun's theorem** (§2.2): on the forward trajectory, with multipliers satisfying the
second condition (`∂L/∂X(j) = 0` for `1 ≤ j ≤ N`), the derivative of the loss
`J(W) = C(X(N))` in the weights of layer `k` equals `∂L/∂W(k)`. -/
theorem lecun {C : E → ℝ} {F : ℕ → E → Θ → E} {x0 : E} {W : ℕ → Θ} {N k : ℕ} (hk : k < N)
    {DX : ℕ → E →L[ℝ] E} {DW : Θ →L[ℝ] E} {g : E →L[ℝ] ℝ}
    (hDX : ∀ j, 1 ≤ j → j < N → HasFDerivAt (fun x => F j x (W j)) (DX j) (forward F x0 W j))
    (hDW : HasFDerivAt (fun w => F k (forward F x0 W k) w) DW (W k))
    (hC : HasFDerivAt C g (forward F x0 W N)) {B : ℕ → E →L[ℝ] ℝ}
    (hN : g + B N = 0) (hX : ∀ j, 1 ≤ j → j < N → B j - (B (j + 1)).comp (DX j) = 0) :
    HasFDerivAt (fun v => C (forward F x0 (Function.update W k v) N))
      (-((B (k + 1)).comp DW)) (W k) := by
  refine hasFDerivAt_loss hk (fun j h1 h2 => hDX j (by omega) h2) hDW hC
    (by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hN)
    (fun j h1 h2 => sub_eq_zero.1 (hX j (by omega) h2))

end LeCunLib

namespace LeCunLib
open LeCun1988
open Finset

section Net
variable {n : ℕ}

theorem cov_apply (b v : Fin n → ℝ) : cov b v = ∑ i, b i * v i := by
  simp [cov]

theorem hasFDerivAt_act {σ σ' : ℝ → ℝ} (hσ : ∀ t, HasDerivAt σ (σ' t) t) (y : Fin n → ℝ) :
    HasFDerivAt (act σ) (dact σ' y) y := by
  rw [hasFDerivAt_pi']
  intro i
  have := HasDerivAt.comp_hasFDerivAt (x := y) (hσ (y i))
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  have e : (fun x => act σ x i) =
      σ ∘ ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := rfl
  rw [e]
  exact this.congr_fderiv (by ext v; simp [dact])

theorem hasFDerivAt_sqerr (D x : Fin n → ℝ) :
    HasFDerivAt (sqerr D) (cov fun i => -(2 * (D i - x i))) x := by
  have h : ∀ i ∈ (univ : Finset (Fin n)),
      HasFDerivAt (fun x : Fin n → ℝ => (D i - x i) ^ 2)
        ((-(2 * (D i - x i))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
    intro i _
    have := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := x)).const_sub (D i)).pow 2
    exact this.congr_fderiv (by ext v; simp)
  unfold sqerr cov
  exact HasFDerivAt.fun_sum h

theorem bvec_N (σ' : ℝ → ℝ) (D : Fin n → ℝ) (X : ℕ → Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (N : ℕ) :
    bvec σ' D X W N N = fun i => 2 * (D i - X N i) := by
  rw [bvec]; simp

theorem bvec_lt (σ' : ℝ → ℝ) (D : Fin n → ℝ) (X : ℕ → Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {N k : ℕ} (hk : k < N) :
    bvec σ' D X W N k = fun j => ∑ i, yvec σ' D X W N k i *
      (W k (fun m => if j = m then 1 else 0)) i := by
  rw [bvec, dif_neg (by omega)]; rfl

theorem dact_apply (σ' : ℝ → ℝ) (y w : Fin n → ℝ) (i : Fin n) :
    dact σ' y w i = σ' (y i) * w i := by
  simp [dact]

/-- One backward step: the covector of `b j = W jᵀ y j` equals `cov (b (j+1)) ∘ σ'-diag ∘ W j`. -/
theorem back_step (σ' : ℝ → ℝ) (D : Fin n → ℝ) (X : ℕ → Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {N j : ℕ} (hj : j < N) (v : Fin n → ℝ) :
    cov (bvec σ' D X W N j) v =
      cov (bvec σ' D X W N (j + 1)) (dact σ' (W j (X j)) (W j v)) := by
  have hW : ∀ i, (W j v) i = ∑ m, v m * (W j (fun l => if m = l then 1 else 0)) i := by
    intro i
    have := (W j).toLinearMap.pi_apply_eq_sum_univ v
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, Finset.sum_apply]
    simp
  rw [cov_apply, cov_apply, bvec_lt σ' D X W hj]
  simp only [dact_apply, hW, yvec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **LeCun (1988), eqs. (5)-(9) for a layered network.** Layers `X (k+1) = σ (W k (X k))`,
squared error `∑ i (D i - X N i)^2`. With the backward vectors `bvec` (eqs. 5, 8) and
error signals `yvec` (eq. 7), the derivative of the error in the weight map `W k` is
`V ↦ -∑ i, y k i * (V (X k)) i`, i.e. the gradient is `-(y k) (X k)ᵀ`, so gradient descent is
LeCun's update (9): `W k ← W k + λ y k (X k)ᵀ`. -/
theorem lecun_net {σ σ' : ℝ → ℝ} (hσ : ∀ t, HasDerivAt σ (σ' t) t) (D x0 : Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {N k : ℕ} (hk : k < N) :
    HasFDerivAt (fun V => sqerr D (forward (netF σ) x0 (Function.update W k V) N))
      (-((cov (yvec σ' D (forward (netF σ) x0 W) W N k)).comp
          (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (forward (netF σ) x0 W k)))) (W k) := by
  set X := forward (netF σ) x0 W with hXdef
  have key := lecun (C := sqerr D) (F := netF σ) (x0 := x0) (W := W) hk
    (DX := fun j => (dact σ' (W j (X j))).comp (W j))
    (DW := (dact σ' (W k (X k))).comp (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (X k)))
    (g := cov fun i => -(2 * (D i - X N i)))
    (B := fun j => cov (bvec σ' D X W N j))
    (fun j _ _ => (hasFDerivAt_act hσ (W j (X j))).comp (X j) (W j).hasFDerivAt)
    ((hasFDerivAt_act hσ (W k (X k))).comp (W k)
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (X k)).hasFDerivAt)
    (hasFDerivAt_sqerr D (X N)) ?_ ?_
  · refine key.congr_fderiv ?_
    ext V
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, cov_apply, dact_apply, yvec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · ext v
    simp only [add_apply, cov_apply, bvec_N, zero_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · intro j _ hj
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      zero_apply]
    rw [back_step σ' D X W hj v, sub_self]

/-- The same for LeCun's logistic sigmoid `σ(t) = 1/(1+e^{-t})`, `σ' = σ (1 - σ)`. -/
theorem lecun_sigmoid (D x0 : Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {N k : ℕ} (hk : k < N) :
    HasFDerivAt (fun V => sqerr D (forward (netF Real.sigmoid) x0 (Function.update W k V) N))
      (-((cov (yvec (fun t => Real.sigmoid t * (1 - Real.sigmoid t)) D
          (forward (netF Real.sigmoid) x0 W) W N k)).comp
          (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (forward (netF Real.sigmoid) x0 W k)))) (W k) :=
  lecun_net Real.hasDerivAt_sigmoid D x0 W hk

end Net
end LeCunLib

open LeCun1988

theorem solution {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {F : ℕ → E → Θ → E} {x0 : E} {W : ℕ → Θ} {C : E → ℝ} {N k : ℕ}
    (hk : k < N) {DX : ℕ → E →L[ℝ] E} {DW : Θ →L[ℝ] E} {g : E →L[ℝ] ℝ}
    (hDX : ∀ j, k < j → j < N → HasFDerivAt (fun x => F j x (W j)) (DX j) (forward F x0 W j))
    (hDW : HasFDerivAt (fun w => F k (forward F x0 W k) w) DW (W k))
    (hC : HasFDerivAt C g (forward F x0 W N))
    {B : ℕ → E →L[ℝ] ℝ} (hBN : B N = -g)
    (hB : ∀ j, k < j → j < N → B j = (B (j + 1)).comp (DX j)) :
    HasFDerivAt (fun v => C (forward F x0 (Function.update W k v) N))
      (-((B (k + 1)).comp DW)) (W k) :=
  LeCunLib.hasFDerivAt_loss hk hDX hDW hC hBN hB
