-- Prove2me | solution 1 for QuantumWalkSearch.ApproxRAA.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T01:16:01.966113+00:00
-- url     : https://prove2.me/submissions/dbfdd3bf-40b6-404b-8e8b-d5530c853823

import Mathlib
import Definitions.hex_f7.hex_e2.Def_QuantumWalkSearch_ApproxRAA_Setting
import Definitions.hex_fc.hex_3a.Def_QuantumWalkSearch_ApproxRAA_Circuit
import Definitions.hex_f4.hex_d2.Def_QuantumWalkSearch_ApproxRAA_Tolerant
import Theorems.hex_7d.hex_31.Thm_QuantumWalkSearch_ApproxRAA_amplitude_step
import Theorems.hex_7d.hex_9a.Thm_QuantumWalkSearch_ApproxRAA_etilde_le
import Theorems.hex_18.hex_0a.Thm_QuantumWalkSearch_ApproxRAA_drift_total

namespace QuantumWalkSearch.ApproxRAA

open Matrix

theorem norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) : ‖act U v‖ = ‖v‖ := by
  unfold act
  have h : inner ℂ (WithLp.toLp 2 (U *ᵥ v.ofLp) : EuclideanSpace ℂ ι)
      (WithLp.toLp 2 (U *ᵥ v.ofLp)) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec]
    rw [mem_unitaryGroup_iff'] at hU
    rw [show Uᴴ * U = 1 from hU, one_mulVec, dotProduct_comm]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h3 : ‖(WithLp.toLp 2 (U *ᵥ v.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 = ‖v‖ ^ 2 := by
    exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

theorem submatrix_equiv_mem_unitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) (hA : A ∈ unitaryGroup n ℂ) (e : m ≃ n) :
    A.submatrix e e ∈ unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff'] at hA ⊢
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, hA, submatrix_one_equiv]

theorem flipMarked_mem_unitary {X ρ : Type*} [Fintype X] [Fintype ρ] [DecidableEq X]
    [DecidableEq ρ] (M : Finset X) : flipMarked (ρ := ρ) M ∈ unitaryGroup (X × ρ) ℂ := by
  rw [mem_unitaryGroup_iff', flipMarked, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  by_cases h : p.1 ∈ M <;> simp [h]

variable {X : Type*} [Fintype X] [DecidableEq X] {κ : ℕ → Type*} [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)]

/-- Split the registers into register `ii` (kept with `H`) and the rest. -/
def splitEquiv (T : ℕ) (ii : Fin T) :
    X × X × Regs κ T ≃ (X × X × κ (ii.val + 1)) × (∀ j : {j : Fin T // j ≠ ii}, κ (j.1.val + 1)) where
  toFun p := ((p.1, p.2.1, p.2.2 ii), fun j => p.2.2 j.1)
  invFun q := (q.1.1, q.1.2.1, (Equiv.piSplitAt ii (fun j : Fin T => κ (j.val + 1))).symm (q.1.2.2, q.2))
  left_inv p := by
    obtain ⟨x, y, r⟩ := p
    have := (Equiv.piSplitAt ii (fun j : Fin T => κ (j.val + 1))).symm_apply_apply r
    simp only [Prod.mk.injEq, true_and]
    exact this
  right_inv q := by
    obtain ⟨⟨x, y, a⟩, w⟩ := q
    have := (Equiv.piSplitAt ii (fun j : Fin T => κ (j.val + 1))).apply_symm_apply (a, w)
    rw [Prod.ext_iff] at this
    simp only [Prod.mk.injEq, true_and]
    exact ⟨this.1, this.2⟩

theorem controlledR_eq (z : ∀ i, κ i) (R : ∀ i, Matrix (X × X × κ i) (X × X × κ i) ℂ)
    (T : ℕ) (ii : Fin T) :
    controlledR z R T ii = (blockDiagonal fun w : (∀ j : {j : Fin T // j ≠ ii}, κ (j.1.val + 1)) =>
      if ∃ j : {j : Fin T // j ≠ ii}, j.1 < ii ∧ w j ≠ z (j.1.val + 1) then -1
      else R (ii.val + 1)).submatrix (splitEquiv T ii) (splitEquiv T ii) := by
  ext ⟨x, y, r⟩ ⟨x', y', r'⟩
  have hbad : (∃ j : Fin T, j < ii ∧ r' j ≠ z (j.val + 1)) ↔
      ∃ j : {j : Fin T // j ≠ ii}, j.1 < ii ∧ r' j.1 ≠ z (j.1.val + 1) :=
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, ne_of_lt hj⟩, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨j.1, hj, h⟩⟩
  have hoff : (∀ j : Fin T, j ≠ ii → r j = r' j) ↔
      ((fun j : {j : Fin T // j ≠ ii} => r j.1) = fun j : {j : Fin T // j ≠ ii} => r' j.1) := by
    rw [funext_iff]
    exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
  have heq : r = r' ↔ r ii = r' ii ∧
      ((fun j : {j : Fin T // j ≠ ii} => r j.1) = fun j : {j : Fin T // j ≠ ii} => r' j.1) := by
    rw [← hoff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
    · rintro ⟨h1, h2⟩
      funext j
      by_cases hj : j = ii
      · subst hj; exact h1
      · exact h2 j hj
  simp only [controlledR, submatrix_apply, splitEquiv, Equiv.coe_fn_mk, blockDiagonal_apply]
  by_cases hw : (fun j : {j : Fin T // j ≠ ii} => r j.1) = fun j : {j : Fin T // j ≠ ii} => r' j.1
  · rw [if_pos hw]
    have hw' : ∀ j : {j : Fin T // j ≠ ii}, r j.1 = r' j.1 := fun j => congrFun hw j
    by_cases hb : ∃ j : Fin T, j < ii ∧ r' j ≠ z (j.val + 1)
    · have hb2 : ∃ j : {j : Fin T // j ≠ ii}, j.1 < ii ∧ r j.1 ≠ z (j.1.val + 1) := by
        obtain ⟨j, hj, h⟩ := hbad.1 hb
        exact ⟨j, hj, by rw [hw' j]; exact h⟩
      rw [if_pos hb, if_pos hb2]
      simp only [Prod.mk.injEq, heq, hw, and_true]
      split_ifs <;> simp_all
    · have hb2 : ¬ ∃ j : {j : Fin T // j ≠ ii}, j.1 < ii ∧ r j.1 ≠ z (j.1.val + 1) := by
        rintro ⟨j, hj, h⟩
        exact hb ⟨j.1, hj, by rw [← hw' j]; exact h⟩
      rw [if_neg hb, if_neg hb2, if_pos (hoff.2 hw)]
  · rw [if_neg hw]
    have hr : r ≠ r' := fun h => hw (heq.1 h).2
    have ho : ¬ ∀ j : Fin T, j ≠ ii → r j = r' j := fun h => hw (hoff.1 h)
    simp [hr, ho]

theorem controlledR_mem_unitary (z : ∀ i, κ i) (R : ∀ i, Matrix (X × X × κ i) (X × X × κ i) ℂ)
    (hR : ∀ i, 1 ≤ i → R i ∈ unitaryGroup (X × X × κ i) ℂ) (T : ℕ) (ii : Fin T) :
    controlledR z R T ii ∈ unitaryGroup (X × X × Regs κ T) ℂ := by
  rw [controlledR_eq]
  apply submatrix_equiv_mem_unitary
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul]
  refine (congrArg blockDiagonal (funext fun w => ?_)).trans blockDiagonal_one
  split_ifs
  · simp
  · have := hR (ii.val + 1) (by omega)
    rw [mem_unitaryGroup_iff'] at this
    exact this

theorem approxRAA_mem_unitary (M : Finset X) (z : ∀ i, κ i)
    (R : ∀ i, Matrix (X × X × κ i) (X × X × κ i) ℂ)
    (hR : ∀ i, 1 ≤ i → R i ∈ unitaryGroup (X × X × κ i) ℂ) (T : ℕ) :
    ∀ n, approxRAA M z R T n ∈ unitaryGroup (X × X × Regs κ T) ℂ
  | 0 => by rw [approxRAA]; exact one_mem _
  | n + 1 => by
    have ih := approxRAA_mem_unitary M z R hR T n
    rw [approxRAA]
    split_ifs with h
    · refine mul_mem (mul_mem (mul_mem (mul_mem ih (controlledR_mem_unitary z R hR T _)) ?_)
        (flipMarked_mem_unitary M)) ih
      rw [← star_eq_conjTranspose]; exact Unitary.star_mem ih
    · exact ih

theorem act_markedProj_apply {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (M : Finset X)
    (v : EuclideanSpace ℂ (X × ρ)) (p : X × ρ) :
    act (markedProj M) v p = if p.1 ∈ M then v p else 0 := by
  simp only [act, markedProj, PiLp.toLp_apply, mulVec_diagonal]
  split_ifs <;> simp

theorem norm_markedProj_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (M : Finset X)
    (v : EuclideanSpace ℂ (X × ρ)) : ‖act (markedProj M) v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro p _
  rw [act_markedProj_apply]
  split_ifs <;> simp

theorem act_markedProj_empty {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (v : EuclideanSpace ℂ (X × ρ)) : act (markedProj (∅ : Finset X)) v = 0 := by
  ext p
  rw [act_markedProj_apply]
  simp

theorem norm_tensorZero {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (z : ρ)
    (ψ : EuclideanSpace ℂ (X × X)) : ‖tensorZero z ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [tensorZero, PiLp.toLp_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [apply_ite]

theorem markedProj_tensorZero {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (M : Finset X) (z : ρ)
    (ψ : EuclideanSpace ℂ (X × X)) :
    act (markedProj M) (tensorZero z ψ) = tensorZero z (act (markedProj M) ψ) := by
  ext p
  rw [act_markedProj_apply]
  simp only [tensorZero, PiLp.toLp_apply, act_markedProj_apply]
  split_ifs <;> simp_all

theorem sqrt_two_div_two_le_sin {x : ℝ} (h1 : Real.pi / 4 ≤ x) (h2 : x ≤ 3 * Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ Real.sin x := by
  have hpi := Real.pi_pos
  rw [← Real.sin_pi_div_four]
  rcases le_total x (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `ϕ ≤ π/3` from `sin ϕ ≤ 0.72` on `[0, π/2]`. -/
theorem le_pi_div_three_of_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2)
    (hs : Real.sin x ≤ 72 / 100) : x ≤ Real.pi / 3 := by
  by_contra h
  push Not at h
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h
  rw [Real.sin_pi_div_three] at this
  have h3 : (144 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `|f s − f u| ≤ L |s − u|` for `f x = 3x − 4x³` when `s² + su + u² ≤ (3 + L)/4`. -/
theorem cubic_lip {s u L : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hL : 3 ≤ L)
    (h : s ^ 2 + s * u + u ^ 2 ≤ (3 + L) / 4) :
    |(3 * s - 4 * s ^ 3) - (3 * u - 4 * u ^ 3)| ≤ L * |s - u| := by
  have hf : (3 * s - 4 * s ^ 3) - (3 * u - 4 * u ^ 3) = (s - u) * (3 - 4 * (s ^ 2 + s * u + u ^ 2)) := by
    ring
  rw [hf, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hs hu]

/-- Lemma 1's argument as a statement about real numbers. -/
theorem lemma1_real (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 40) (θ : ℝ) (hθ : 0 < θ) (t : ℕ)
    (ht : IsFirstHit θ t) (ϕ : ℕ → ℝ) (h0 : ϕ 0 = θ) (hϕ0 : ∀ n, 0 ≤ ϕ n)
    (hϕ1 : ∀ n, ϕ n ≤ Real.pi / 2)
    (hstep : ∀ n, n < t → ϕ n ≤ Real.pi / 3 →
      |Real.sin (ϕ (n + 1)) - Real.sin (3 * ϕ n)| ≤ beta γ (n + 1) * |Real.sin (2 * ϕ n)|) :
    1 / Real.sqrt 2 - γ ≤ Real.sin (ϕ t) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hs2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have hs2b : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hs2]
  set a : ℕ → ℝ := fun n => (3 : ℝ) ^ n * θ with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hsucc : ∀ n, a (n + 1) = 3 * a n := fun n => by simp only [ha, pow_succ]; ring
  have hat := ht.1
  have hlt : ∀ s, s < t → a s < Real.pi / 4 := by
    intro s hs
    by_contra hc
    push Not at hc
    have hni := ht.2 s hs
    have hgt : 3 * Real.pi / 4 < a s := by
      by_contra hc2; push Not at hc2; exact hni ⟨hc, hc2⟩
    have : a s ≤ a t := by
      simp only [ha]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs.le) hθ.le
    exact absurd hat.2 (by simp only [ha] at this hgt ⊢; linarith)
  have hE := fun i hi => etilde_le γ θ hγ hθ.le t (by linarith [hat.2]) i hi
  have hbeta : ∀ n, 0 ≤ beta γ n := fun n => by unfold beta; positivity
  have hE0 : ∀ n, 0 ≤ etilde γ θ n := by
    intro n; induction n with
    | zero => simp [etilde]
    | succ n ih => rw [etilde]; have := hbeta (n + 1); have := ha0 n; positivity
  have hEa : ∀ i, i ≤ t → etilde γ θ i ≤ γ * a i / Real.pi := fun i hi => (hE i hi).1
  have hEle : ∀ i, i ≤ t → etilde γ θ i ≤ a i / 4 := by
    intro i hi
    have := hEa i hi
    have : γ * a i / Real.pi ≤ a i / 4 := by
      rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith [ha0 i]
    linarith
  have hsinϕ : ∀ n, 0 ≤ Real.sin (ϕ n) := fun n =>
    Real.sin_nonneg_of_nonneg_of_le_pi (hϕ0 n) (by linarith [hϕ1 n])
  -- one step of the recursion, with Lipschitz constant `L`
  have key : ∀ n, n < t → ∀ L : ℝ, 3 ≤ L →
      Real.sin (ϕ n) ^ 2 + Real.sin (ϕ n) * Real.sin (a n) + Real.sin (a n) ^ 2 ≤ (3 + L) / 4 →
      Real.sin (ϕ n) ≤ 72 / 100 →
      Real.sin (ϕ n) ≤ 2 * a n →
      |Real.sin (ϕ (n + 1)) - Real.sin (a (n + 1))| ≤
        4 * beta γ (n + 1) * a n + L * |Real.sin (ϕ n) - Real.sin (a n)| := by
    intro n hn L hL hq h72 h2a
    have hst := hstep n hn (le_pi_div_three_of_sin (hϕ0 n) (hϕ1 n) h72)
    have hcos : 0 ≤ Real.cos (ϕ n) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hϕ0 n], hϕ1 n⟩
    have hsin2 : |Real.sin (2 * ϕ n)| ≤ 2 * Real.sin (ϕ n) := by
      rw [Real.sin_two_mul, abs_of_nonneg (by have := hsinϕ n; positivity)]
      nlinarith [Real.cos_le_one (ϕ n), hsinϕ n]
    have hua : 0 ≤ Real.sin (a n) := Real.sin_nonneg_of_nonneg_of_le_pi (ha0 n)
      (by have := hlt n hn; linarith)
    have hlip := cubic_lip (hsinϕ n) hua hL hq
    rw [← Real.sin_three_mul, ← Real.sin_three_mul, ← hsucc] at hlip
    have hb := hbeta (n + 1)
    calc |Real.sin (ϕ (n + 1)) - Real.sin (a (n + 1))|
        ≤ |Real.sin (ϕ (n + 1)) - Real.sin (3 * ϕ n)| +
            |Real.sin (3 * ϕ n) - Real.sin (a (n + 1))| := abs_sub_le _ _ _
      _ ≤ beta γ (n + 1) * (2 * Real.sin (ϕ n)) + L * |Real.sin (ϕ n) - Real.sin (a n)| := by
          gcongr
          exact hst.trans (mul_le_mul_of_nonneg_left hsin2 hb)
      _ ≤ 4 * beta γ (n + 1) * a n + L * |Real.sin (ϕ n) - Real.sin (a n)| := by
          nlinarith
  have hsa : ∀ n, Real.sin (a n) ≤ a n := fun n => Real.sin_le (ha0 n)
  have P : ∀ n, n < t → |Real.sin (ϕ n) - Real.sin (a n)| ≤ etilde γ θ n := by
    intro n
    induction n with
    | zero => intro _; simp [ha, h0, etilde]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have han : a n < Real.pi / 12 := by have := hlt (n + 1) hn; rw [hsucc] at this; linarith
      have hEn := hEle n (by omega)
      have hσ : Real.sin (ϕ n) ≤ Real.sin (a n) + etilde γ θ n := by
        have := (abs_le.1 ih').2; linarith
      have hua : 0 ≤ Real.sin (a n) := Real.sin_nonneg_of_nonneg_of_le_pi (ha0 n) (by linarith)
      have hσ2 : Real.sin (ϕ n) ≤ 2 * a n := by linarith [hsa n]
      have hk := key n (by omega) 3 le_rfl (by nlinarith [hsinϕ n, hsa n]) (by linarith)
        hσ2
      rw [etilde]
      nlinarith [hbeta (n + 1)]
  rcases Nat.eq_zero_or_eq_succ_pred t with h | h
  · rw [h, h0]
    have := hat; rw [h] at this; simp only [ha, pow_zero, one_mul] at this
    linarith [sqrt_two_div_two_le_sin this.1 this.2]
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t.pred, h⟩
    have hm : m < m + 1 := by omega
    have Pm := P m hm
    have ham := hlt m hm
    have hEm := hEa m hm.le
    have hEt := hEa (m + 1) le_rfl
    have hEm4 := hEle m hm.le
    have hua : 0 ≤ Real.sin (a m) := Real.sin_nonneg_of_nonneg_of_le_pi (ha0 m) (by linarith)
    have hum : Real.sin (a m) ≤ Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha0 m]) (by linarith) ham.le
    have hσ : Real.sin (ϕ m) ≤ Real.sin (a m) + etilde γ θ m := by
      have := (abs_le.1 Pm).2; linarith
    have hEmγ : etilde γ θ m ≤ γ / 4 := by
      have : γ * a m / Real.pi ≤ γ / 4 := by
        rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
      linarith
    have hσ72 : Real.sin (ϕ m) ≤ 72 / 100 := by linarith
    have hk := key m hm 4 (by norm_num) (by nlinarith [hsinϕ m]) hσ72 (by linarith [hsa m])
    have hut : Real.sqrt 2 / 2 ≤ Real.sin (a (m + 1)) := sqrt_two_div_two_le_sin hat.1 hat.2
    have het : etilde γ θ (m + 1) = 4 * beta γ (m + 1) * a m + 3 * etilde γ θ m := by
      rw [etilde]
    have hEtγ : γ * a (m + 1) / Real.pi ≤ 3 * γ / 4 := by
      rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith [hat.2]
    have hmγ : γ * a m / Real.pi ≤ γ / 4 := by
      rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
    have := (abs_le.1 hk).1
    have h2 := (abs_le.1 Pm).2
    nlinarith

theorem sin_arcsin_le {x : ℝ} (hx : 0 ≤ x) : Real.sin (Real.arcsin x) ≤ x := by
  rcases le_total x 1 with h | h
  · rw [Real.sin_arcsin (by linarith) h]
  · rw [Real.arcsin_of_one_le h, Real.sin_pi_div_two]; exact h

theorem act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by
  simp [act]

theorem act_sub {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A u - act A v = act A (u - v) := by
  ext i
  simp [act, mulVec_sub]

theorem norm_leftover_le (M : Finset X) (z : ∀ i, κ i)
    (R : ∀ i, Matrix (X × X × κ i) (X × X × κ i) ℂ) (piState : EuclideanSpace ℂ (X × X))
    (hπ : ‖piState‖ = 1) (T : ℕ) : ∀ k, ‖leftover M z R piState T k‖ ≤ 1
  | 0 => by rw [leftover, initState, norm_tensorZero, hπ]
  | k + 1 => by
    rw [leftover, normalize, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    set v := act (unmarkedProj M) (act (approxRAA M z R T (k + 1)) (leftover M z R piState T k))
    by_cases hv : ‖v‖ = 0
    · simp [hv]
    · rw [inv_mul_cancel₀ hv]

theorem lemma_2_main {X : Type*} [Fintype X] [DecidableEq X] {κ : ℕ → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (M : Finset X) (piState : EuclideanSpace ℂ (X × X)) (hπ : ‖piState‖ = 1)
    (z : ∀ i, κ i) (R : ∀ i, Matrix (X × X × κ i) (X × X × κ i) ℂ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 40) (hR : ApproxReflections piState z R γ)
    (ε : ℝ) (hε : 0 < ε) (hεp : 0 < markedWeight M piState → ε ≤ markedWeight M piState)
    (tmax : ℕ) (htmax : IsFirstHit (Real.arcsin (Real.sqrt ε)) tmax) :
    (M = ∅ → successProb M z R piState tmax = 0) ∧
      (0 < markedWeight M piState → 1 / 12 - 3 * γ ≤ successProb M z R piState tmax) := by
  constructor
  · rintro rfl
    simp [successProb, markedWeight, attemptProb, act_markedProj_empty]
  intro hp
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have hs2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have hs2b : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  set p := markedWeight M piState with hpdef
  have hPπ : ‖act (markedProj M) piState‖ ^ 2 = p := rfl
  have hp1 : p ≤ 1 := by
    rw [← hPπ]
    have := norm_markedProj_le M piState
    rw [hπ] at this
    nlinarith [norm_nonneg (act (markedProj M) piState)]
  set θ := Real.arcsin (Real.sqrt p) with hθdef
  have hθ : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hp)
  have hθπ : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hex : ∃ s : ℕ, Real.pi / 4 ≤ (3 : ℝ) ^ s * θ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.pi / 4 / θ) (by norm_num : (1 : ℝ) < 3)
    exact ⟨n, by rw [div_lt_iff₀ hθ] at hn; linarith⟩
  classical
  set t := Nat.find hex with htdef
  have ht : IsFirstHit θ t := by
    refine ⟨⟨Nat.find_spec hex, ?_⟩, fun s hs h => Nat.find_min hex hs h.1⟩
    rcases Nat.eq_zero_or_eq_succ_pred t with h | h
    · rw [h, pow_zero, one_mul]; linarith
    · have := Nat.find_min hex (show t.pred < t by omega)
      push Not at this
      rw [h, pow_succ]
      nlinarith
  have htle : t ≤ tmax := by
    by_contra hc
    push Not at hc
    have h1 := Nat.find_min hex hc
    push Not at h1
    have h2 : Real.arcsin (Real.sqrt ε) ≤ θ :=
      Real.arcsin_le_arcsin (Real.sqrt_le_sqrt (hεp hp))
    have h3 := htmax.1.1
    have : (3 : ℝ) ^ tmax * Real.arcsin (Real.sqrt ε) ≤ (3 : ℝ) ^ tmax * θ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  -- Lemma 1 at `tmax` registers
  have hS : 1 / Real.sqrt 2 - γ ≤ ‖act (markedProj M) (phi M z R piState tmax t)‖ := by
    have h := lemma1_real γ hγ hγ' θ hθ t ht
      (fun n => markedAngle M (phi M z R piState tmax n))
      (by
        simp only [markedAngle, phi, approxRAA, act_one, initState, markedProj_tensorZero,
          norm_tensorZero, hθdef]
        rw [← hPπ, Real.sqrt_sq (norm_nonneg _)])
      (fun n => Real.arcsin_nonneg.2 (norm_nonneg _))
      (fun n => Real.arcsin_le_pi_div_two _)
      (fun n hn hangle => amplitude_step M piState hπ z R γ hγ hR tmax ⟨n, by omega⟩ hangle)
    exact h.trans (sin_arcsin_le (norm_nonneg _))
  have hU := approxRAA_mem_unitary M z R hR.unitary tmax
  have hA : ∀ i, 0 ≤ attemptProb M z R piState tmax i ∧ attemptProb M z R piState tmax i ≤ 1 := by
    intro i
    refine ⟨by unfold attemptProb; positivity, ?_⟩
    unfold attemptProb tolState
    have h1 := norm_markedProj_le M
      (act (approxRAA M z R tmax i) (leftover M z R piState tmax (i - 1)))
    rw [norm_act_unitary _ (hU i)] at h1
    have h2 := norm_leftover_le M z R piState hπ tmax (i - 1)
    have h3 := norm_nonneg (act (markedProj M)
      (act (approxRAA M z R tmax i) (leftover M z R piState tmax (i - 1))))
    nlinarith
  set P := ∏ i ∈ Finset.Icc 1 tmax, (1 - attemptProb M z R piState tmax i) with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => by linarith [(hA i).2]
  have hP1 : P ≤ 1 := Finset.prod_le_one (fun i _ => by linarith [(hA i).2])
    (fun i _ => by linarith [(hA i).1])
  have hnum : ∀ L : ℝ, 3144 / 10000 - 17 * γ / 8 ≤ L → 1 / 12 - 3 * γ ≤ L ^ 2 := by
    intro L hL
    have : 0 < 3144 / 10000 - 17 * γ / 8 := by linarith
    nlinarith
  unfold successProb
  rw [← hpdef, ← hP]
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · -- t = 0: the classical sample already succeeds with probability `p ≥ (1/√2 − γ)²`
    have hS0 := hS
    rw [h0] at hS0
    simp only [phi, approxRAA, act_one, initState, markedProj_tensorZero, norm_tensorZero] at hS0
    have : 1 / 12 - 3 * γ ≤ p := by
      rw [← hPπ]; apply hnum; rw [hs2] at hS0; linarith
    nlinarith
  · -- attempt `t` succeeds with probability `≥ (1/√2 − γ − π/8 − 9γ/8)²`
    have hd := drift_total M piState hπ z R γ hγ hγ' hR t ht tmax htle
    have hψ : ‖act (markedProj M) (phi M z R piState tmax t)‖ -
        ‖act (markedProj M) (tolState M z R piState tmax t)‖ ≤ Real.pi / 8 + 9 * γ / 8 := by
      refine (norm_sub_norm_le _ _).trans ?_
      rw [act_sub]
      exact (norm_markedProj_le M _).trans (by rw [norm_sub_rev]; exact hd)
    have hat : 1 / 12 - 3 * γ ≤ attemptProb M z R piState tmax t := by
      unfold attemptProb; apply hnum; rw [hs2] at hS; linarith
    have hmem : t ∈ Finset.Icc 1 tmax := Finset.mem_Icc.2 ⟨hpos, htle⟩
    have hPt : P ≤ 1 - attemptProb M z R piState tmax t := by
      rw [hP, ← Finset.mul_prod_erase _ _ hmem]
      have h1 : ∏ i ∈ (Finset.Icc 1 tmax).erase t, (1 - attemptProb M z R piState tmax i) ≤ 1 :=
        Finset.prod_le_one (fun i _ => by linarith [(hA i).2]) (fun i _ => by linarith [(hA i).1])
      have h2 : 0 ≤ 1 - attemptProb M z R piState tmax t := by linarith [(hA t).2]
      nlinarith
    have hp0 : 0 ≤ p := hp.le
    nlinarith [(hA t).1, (hA t).2]

end QuantumWalkSearch.ApproxRAA

theorem solution {X : Type*} [Fintype X] [DecidableEq X] {κ : ℕ → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (M : Finset X) (piState : EuclideanSpace ℂ (X × X)) (hπ : ‖piState‖ = 1)
    (z : ∀ i, κ i) (R : ∀ i, Matrix (X × X × κ i) (X × X × κ i) ℂ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 40)
    (hR : QuantumWalkSearch.ApproxRAA.ApproxReflections piState z R γ)
    (ε : ℝ) (hε : 0 < ε)
    (hεp : 0 < QuantumWalkSearch.ApproxRAA.markedWeight M piState →
      ε ≤ QuantumWalkSearch.ApproxRAA.markedWeight M piState)
    (tmax : ℕ) (htmax : QuantumWalkSearch.ApproxRAA.IsFirstHit (Real.arcsin (Real.sqrt ε)) tmax) :
    (M = ∅ → QuantumWalkSearch.ApproxRAA.successProb M z R piState tmax = 0) ∧
      (0 < QuantumWalkSearch.ApproxRAA.markedWeight M piState →
        1 / 12 - 3 * γ ≤ QuantumWalkSearch.ApproxRAA.successProb M z R piState tmax) :=
  QuantumWalkSearch.ApproxRAA.lemma_2_main M piState hπ z R γ hγ hγ' hR ε hε hεp tmax htmax
