-- Prove2me | solution 1 for InterferenceDecision.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:38:43.121421+00:00
-- url     : https://prove2.me/submissions/4e6afe07-2471-4b71-bb27-4fdd9a74bcee

import Mathlib
import Definitions.hex_49.hex_a3.Def_InterferenceDecision_CramerRao
import Theorems.hex_7b.hex_cc.Thm_InterferenceDecision_bd_pasta
import Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec

open Finset

namespace CRp
open InterferenceDecision InterferenceDecision.Platform
open scoped Matrix

variable {K : ℕ}

lemma tau_nonneg (P : Platform K) (hP : P.Valid) (k : Fin (K + 1)) : 0 ≤ P.tau k := by
  obtain ⟨_, _, _, _, h0, hpos, _⟩ := hP
  by_cases hk : k = 0
  · subst hk; rw [h0]
  · exact (hpos k hk).le

lemma kernel_nonneg (P : Platform K) (hP : P.Valid) (m k' : Fin (K + 1)) :
    0 ≤ P.interKernel m k' := by
  have hl := hP.2.1
  unfold Platform.interKernel
  split_ifs
  · apply mul_nonneg
    · apply prod_nonneg; intro κ _
      have := tau_nonneg P hP κ
      positivity
    · have := tau_nonneg P hP k'
      positivity
  · exact le_rfl

lemma kernel_zero_pos (P : Platform K) (hP : P.Valid) (m : Fin (K + 1)) :
    0 < P.interKernel m 0 := by
  have hl := hP.2.1
  unfold Platform.interKernel
  rw [if_pos (Fin.zero_le _)]
  apply mul_pos
  · apply prod_pos; intro κ hκ
    simp only [mem_filter, mem_univ, true_and] at hκ
    have : 0 < P.tau κ := hP.2.2.2.2.2.1 κ (by
      intro h; rw [h] at hκ; exact absurd hκ.1 (lt_irrefl _))
    positivity
  · have := tau_nonneg P hP 0
    positivity

lemma kernel_gt (P : Platform K) (m k' : Fin (K + 1)) (h : m < k') :
    P.interKernel m k' = 0 := by
  unfold Platform.interKernel
  rw [if_neg (not_le.2 h)]

lemma kernel_succ (P : Platform K) (hP : P.Valid) (m : Fin (K + 1)) (hm : (m : ℕ) < K)
    (k' : Fin (K + 1)) :
    P.interKernel ⟨m + 1, by omega⟩ k' =
      P.tau ⟨m + 1, by omega⟩ / (P.lam + P.tau ⟨m + 1, by omega⟩) * P.interKernel m k' +
        (if k' = ⟨m + 1, by omega⟩ then P.lam / (P.lam + P.tau ⟨m + 1, by omega⟩) else 0) := by
  have hl := hP.2.1
  have ht := tau_nonneg P hP ⟨m + 1, by omega⟩
  have hne : P.lam + P.tau ⟨m + 1, by omega⟩ ≠ 0 := by positivity
  by_cases h1 : k' = ⟨m + 1, by omega⟩
  · subst h1
    have hlt : m < (⟨m + 1, by omega⟩ : Fin (K + 1)) := by rw [Fin.lt_def]; simp
    rw [kernel_gt P m _ hlt, if_pos rfl]
    unfold Platform.interKernel
    have hemp : (univ.filter fun κ : Fin (K + 1) =>
        (⟨m + 1, by omega⟩ : Fin (K + 1)) < κ ∧ κ ≤ ⟨m + 1, by omega⟩) = ∅ := by
      ext κ; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, notMem_empty,
        iff_false, not_and, not_le]; intro h; omega
    rw [if_pos le_rfl, hemp, prod_empty]
    ring
  · rw [if_neg h1, add_zero]
    by_cases h2 : k' ≤ m
    · have h3 : k' ≤ (⟨m + 1, by omega⟩ : Fin (K + 1)) := by
        rw [Fin.le_def] at h2 ⊢; simp; omega
      have hset : (univ.filter fun κ : Fin (K + 1) => k' < κ ∧ κ ≤ ⟨m + 1, by omega⟩) =
          insert ⟨m + 1, by omega⟩ (univ.filter fun κ => k' < κ ∧ κ ≤ m) := by
        ext κ
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.le_def, Fin.ext_iff]
        rw [Fin.le_def] at h2
        constructor
        · intro h; omega
        · rintro (h | h) <;> omega
      have hnot : (⟨m + 1, by omega⟩ : Fin (K + 1)) ∉ (univ.filter fun κ : Fin (K + 1) => k' < κ ∧ κ ≤ m) := by
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro _ h; rw [Fin.le_def] at h; simp at h
      unfold Platform.interKernel
      rw [if_pos h3, if_pos h2, hset, prod_insert hnot]
      ring
    · have h3 : ¬ k' ≤ (⟨m + 1, by omega⟩ : Fin (K + 1)) := by
        rw [Fin.le_def] at h2 ⊢; rw [Fin.ext_iff] at h1; simp at h1 ⊢; omega
      unfold Platform.interKernel
      rw [if_neg h3, if_neg h2, mul_zero]

lemma kernel_zero_row (P : Platform K) (hP : P.Valid) (k' : Fin (K + 1)) :
    P.interKernel 0 k' = if k' = 0 then 1 else 0 := by
  have hl := hP.2.1
  have h0 : P.tau 0 = 0 := hP.2.2.2.2.1
  split_ifs with h
  · subst h
    unfold Platform.interKernel
    have hemp : (univ.filter fun κ : Fin (K + 1) => (0 : Fin (K + 1)) < κ ∧ κ ≤ 0) = ∅ := by
      ext κ; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; exact lt_irrefl _ (lt_of_lt_of_le h1 h2)
    rw [if_pos le_rfl, hemp, prod_empty, h0, add_zero, div_self hl.ne', mul_one]
  · apply kernel_gt
    exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h)

lemma kernel_rowsum (P : Platform K) (hP : P.Valid) (m : Fin (K + 1)) :
    ∑ k', P.interKernel m k' = 1 := by
  have hl := hP.2.1
  suffices H : ∀ n (hn : n ≤ K), ∑ k', P.interKernel ⟨n, by omega⟩ k' = 1 from H m (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    have : (⟨0, by omega⟩ : Fin (K + 1)) = 0 := rfl
    rw [this]; simp_rw [kernel_zero_row P hP]; simp
  | succ n ih =>
    intro hn
    have := kernel_succ P hP ⟨n, by omega⟩ (by simp; omega)
    simp only at this
    simp_rw [this]
    rw [sum_add_distrib, ← mul_sum, ih (by omega), sum_ite_eq']
    simp only [mem_univ, if_true]
    have ht := tau_nonneg P hP ⟨n + 1, by omega⟩
    have hne : P.lam + P.tau ⟨n + 1, by omega⟩ ≠ 0 := by positivity
    field_simp
    ring

/-- Poisson's equation from the fundamental matrix, for a finite chain with a state `s0`
reachable in one step from everywhere. -/
lemma poisson_general {S : Type*} [Fintype S] [DecidableEq S] (Pm : Matrix S S ℝ) (φ : S → ℝ)
    (ρ : ℝ) (g : S → ℝ) (hPnn : ∀ x x', 0 ≤ Pm x x') (hrow : ∀ x, ∑ x', Pm x x' = 1) (s0 : S)
    (hs0 : ∀ x, 0 < Pm x s0) (hstat : ∀ x', ∑ x, φ x * Pm x x' = φ x') (hsum : ∑ x, φ x = 1)
    (hρ : ∑ x, φ x * g x = ρ) (x : S) :
    ((1 - Pm + Matrix.of (fun (_ : S) x' => φ x'))⁻¹ *ᵥ (fun x => g x - ρ)) x =
      g x - ρ + ∑ x', Pm x x' *
        ((1 - Pm + Matrix.of (fun (_ : S) x' => φ x'))⁻¹ *ᵥ (fun x => g x - ρ)) x' := by
  set A : Matrix S S ℝ := 1 - Pm + Matrix.of (fun (_ : S) x' => φ x') with hAdef
  have hAv : ∀ u : S → ℝ, ∀ x, (A *ᵥ u) x = u x - ∑ x', Pm x x' * u x' + ∑ x', φ x' * u x' := by
    intro u x
    simp only [hAdef, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.sub_apply]
    simp [Matrix.mulVec, dotProduct]
  have hphiA : ∀ u, ∑ x, φ x * (A *ᵥ u) x = ∑ x, φ x * u x := by
    intro u
    simp_rw [hAv, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum, one_mul]
    have : ∑ x, φ x * ∑ x', Pm x x' * u x' = ∑ x', φ x' * u x' := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro x' _
      rw [← hstat x', sum_mul]
      apply sum_congr rfl; intro x _; ring
    rw [this]; ring
  have hinj : ∀ u, A *ᵥ u = 0 → u = 0 := by
    intro u hu
    have hφu : ∑ x, φ x * u x = 0 := by rw [← hphiA u, hu]; simp
    have harm : ∀ x, u x = ∑ x', Pm x x' * u x' := by
      intro x; have := congrFun hu x; rw [hAv, hφu] at this; simp at this; linarith
    have hne : (univ : Finset S).Nonempty := ⟨s0, mem_univ _⟩
    obtain ⟨xM, -, hxM⟩ := exists_max_image univ u hne
    obtain ⟨xm, -, hxm⟩ := exists_min_image univ u hne
    have keyM : u s0 = u xM := by
      have hsum0 : ∑ x', Pm xM x' * (u xM - u x') = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul]; rw [← harm]; ring
      have hterm := (sum_eq_zero_iff_of_nonneg (fun x' _ =>
        mul_nonneg (hPnn _ _) (sub_nonneg.2 (hxM x' (mem_univ _))))).1 hsum0 s0 (mem_univ _)
      rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h (hs0 xM).ne'
      · linarith
    have keym : u s0 = u xm := by
      have hsum0 : ∑ x', Pm xm x' * (u x' - u xm) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul]; rw [← harm]; ring
      have hterm := (sum_eq_zero_iff_of_nonneg (fun x' _ =>
        mul_nonneg (hPnn _ _) (sub_nonneg.2 (hxm x' (mem_univ _))))).1 hsum0 s0 (mem_univ _)
      rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h (hs0 xm).ne'
      · linarith
    have hconst : ∀ x, u x = u s0 := by
      intro x
      have h1 := hxM x (mem_univ _); have h2 := hxm x (mem_univ _)
      linarith
    have : u s0 = 0 := by
      have : ∑ x, φ x * u x = u s0 := by simp_rw [hconst, ← sum_mul, hsum, one_mul]
      linarith
    funext x; rw [hconst x, this]; rfl
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    obtain ⟨u, hu0, hu⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    exact hu0 (hinj u hu)
  have hAinv : A *ᵥ (A⁻¹ *ᵥ (fun x => g x - ρ)) = fun x => g x - ρ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set v := A⁻¹ *ᵥ (fun x => g x - ρ) with hv
  have hφv : ∑ x, φ x * v x = 0 := by
    rw [← hphiA v, hAinv]
    simp_rw [mul_sub, sum_sub_distrib, hρ, ← sum_mul, hsum, one_mul, sub_self]
  have := congrFun hAinv x
  rw [hAv, hφv, add_zero] at this
  linarith

end CRp

open Finset

namespace CRp
open InterferenceDecision InterferenceDecision.Platform
open scoped Matrix

variable {K : ℕ}

lemma booking_p (P : Platform K) (hP : P.Valid) (z : Bool) : BookingAssumption (P.p z) := by
  cases z
  · simpa [Platform.p] using hP.2.2.1
  · simpa [Platform.p] using hP.2.2.2.1

lemma booking_pos {q : Fin (K + 1) → ℝ} (hq : BookingAssumption q) (k : Fin (K + 1))
    (hk : (k : ℕ) < K) : 0 < q k := by
  have h1 : k < Fin.last K := by rw [Fin.lt_def]; simpa using hk
  have := hq.1 h1; rw [hq.2.1] at this; exact this

lemma booking_nonneg {q : Fin (K + 1) → ℝ} (hq : BookingAssumption q) (k : Fin (K + 1)) :
    0 ≤ q k := by
  have := hq.1.antitone (Fin.le_last k); rw [hq.2.1] at this; exact this

lemma bern_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (y : Bool) : 0 ≤ bernPmf r y := by
  cases y <;> simp [bernPmf] <;> linarith

lemma bern_sum (r : ℝ) : ∑ y : Bool, bernPmf r y = 1 := by
  simp [Fintype.sum_bool, bernPmf]

lemma sum_bookStep (ν q : Fin (K + 1) → ℝ) (hqK : q (Fin.last K) = 0) (F : Fin (K + 1) → ℝ) :
    ∑ k, ∑ y : Bool, ν k * bernPmf (q k) y * F (postState k y) =
      ∑ m, bookStep ν q m * F m := by
  have hR : ∑ m, bookStep ν q m * F m = ∑ m, ν m * (1 - q m) * F m +
      ∑ m, (if m = 0 then 0 else ν (m - 1) * q (m - 1) * F m) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro m _
    unfold bookStep; split_ifs with h
    · subst h; ring
    · ring
  rw [hR]
  simp only [Fintype.sum_bool, bernPmf, postState, if_true, Bool.false_eq_true, if_false]
  rw [sum_add_distrib, add_comm]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [hqK, mul_zero, zero_mul, add_zero, Fin.succ_ne_zero, if_false]
  rw [if_pos trivial, zero_add]
  apply sum_congr rfl; intro i _
  have h1 : i.succ - 1 = i.castSucc := by
    ext; rw [Fin.coe_sub_one, if_neg (Fin.succ_ne_zero i)]; simp
  rw [h1]
  congr 2
  ext; simp

lemma phi_stationary (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ)
    (hq : BookingAssumption q) (x' : ArrState K) :
    ∑ x, arrPhi (ctmcStationary (fun k => P.lam * q k) P.tau) q x * P.arrKernel q x x' =
      arrPhi (ctmcStationary (fun k => P.lam * q k) P.tau) q x' := by
  set π := ctmcStationary (fun k => P.lam * q k) P.tau with hπ
  have hp := bd_pasta P hP q (fun k hk => booking_pos hq k hk) hq.2.1 x'.1
  unfold arrPhi arrKernel
  rw [Fintype.sum_prod_type]
  simp only
  have : ∀ k y, π k * bernPmf (q k) y *
      (P.interKernel (postState k y) x'.1 * bernPmf (q x'.1) x'.2) =
      (π k * bernPmf (q k) y * P.interKernel (postState k y) x'.1) * bernPmf (q x'.1) x'.2 := by
    intros; ring
  simp_rw [this, ← sum_mul]
  rw [sum_bookStep π q hq.2.1 (fun m => P.interKernel m x'.1), hp]

lemma spec_q (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (hq : BookingAssumption q) :
    (∀ k, 0 < ctmcStationary (fun k => P.lam * q k) P.tau k) ∧
      ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k = 1 :=
  let h := bd_ctmcStationary_spec (fun k => P.lam * q k) P.tau
    (fun k hk => mul_pos hP.2.1 (booking_pos hq k hk)) hP.2.2.2.2.2.1
  ⟨h.1, h.2.1⟩

lemma arrKernel_nonneg (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ)
    (hq : BookingAssumption q) (x x' : ArrState K) : 0 ≤ P.arrKernel q x x' :=
  mul_nonneg (kernel_nonneg P hP _ _) (bern_nonneg (booking_nonneg hq _) (hq.2.2 _) _)

lemma arrKernel_row (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (x : ArrState K) :
    ∑ x', P.arrKernel q x x' = 1 := by
  unfold arrKernel
  rw [Fintype.sum_prod_type]
  simp only
  simp_rw [← mul_sum, bern_sum, mul_one]
  exact kernel_rowsum P hP _

/-- Poisson's equation for the value function of the arrival chain with booking vector `q`. -/
lemma poisson_q (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (hq : BookingAssumption q)
    (x : ArrState K) :
    valueFn (P.arrKernel q) (arrPhi (ctmcStationary (fun k => P.lam * q k) P.tau) q)
        (∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k) x =
      arrReward x - (∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k) +
        ∑ x', P.arrKernel q x x' *
          valueFn (P.arrKernel q) (arrPhi (ctmcStationary (fun k => P.lam * q k) P.tau) q)
            (∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k) x' := by
  obtain ⟨hpos, hsum⟩ := spec_q P hP q hq
  have hK : 0 < K := hP.1
  unfold valueFn
  refine poisson_general (P.arrKernel q) _ _ arrReward (arrKernel_nonneg P hP q hq)
    (arrKernel_row P hP q) (0, true) ?_ (phi_stationary P hP q hq) ?_ ?_ x
  · intro x
    unfold arrKernel
    exact mul_pos (kernel_zero_pos P hP _) (by simpa [bernPmf] using booking_pos hq 0 hK)
  · rw [Fintype.sum_prod_type]
    simp only [arrPhi]
    simp_rw [← mul_sum, bern_sum, mul_one]; exact hsum
  · rw [Fintype.sum_prod_type]
    simp [arrPhi, arrReward, Fintype.sum_bool, bernPmf, zr]

/-- `h(k) = E[v(k, Y)]` for `Y ∼ Bernoulli(q(k))`. -/
def hfun (q : Fin (K + 1) → ℝ) (v : ArrState K → ℝ) (k : Fin (K + 1)) : ℝ :=
  (1 - q k) * v (k, false) + q k * v (k, true)

noncomputable def Wf (P : Platform K) (q : Fin (K + 1) → ℝ) (v : ArrState K → ℝ) (m : Fin (K + 1)) : ℝ :=
  ∑ k', P.interKernel m k' * hfun q v k'

lemma sum_arrKernel_eq (P : Platform K) (q : Fin (K + 1) → ℝ) (v : ArrState K → ℝ)
    (x : ArrState K) :
    ∑ x', P.arrKernel q x x' * v x' = Wf P q v (postState x.1 x.2) := by
  unfold arrKernel Wf hfun
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro k' _
  simp [Fintype.sum_bool, bernPmf]; ring

lemma Wf_succ (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (v : ArrState K → ℝ)
    (m : Fin (K + 1)) (hm : (m : ℕ) < K) :
    Wf P q v ⟨m + 1, by omega⟩ =
      P.tau ⟨m + 1, by omega⟩ / (P.lam + P.tau ⟨m + 1, by omega⟩) * Wf P q v m +
        P.lam / (P.lam + P.tau ⟨m + 1, by omega⟩) * hfun q v ⟨m + 1, by omega⟩ := by
  unfold Wf
  simp_rw [kernel_succ P hP m hm, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true]

lemma Wf_zero (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (v : ArrState K → ℝ) :
    Wf P q v 0 = hfun q v 0 := by
  unfold Wf
  simp_rw [kernel_zero_row P hP, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

lemma stateOf_val {n : ℕ} (h : n ≤ K) : (stateOf K n : ℕ) = n := by
  simp [stateOf]; omega

lemma stateOf_succ {n : ℕ} (h : n < K) :
    stateOf K (n + 1) = ⟨(stateOf K n : ℕ) + 1, by rw [stateOf_val h.le]; omega⟩ := by
  ext; simp [stateOf]; omega

lemma stateOf_fin (k : Fin (K + 1)) : stateOf K (k : ℕ) = k := by
  ext; simp [stateOf]; omega

/-- The equations of Lemma A.1 from Poisson's equation alone. -/
theorem lemmaA1_alg (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (ρ : ℝ)
    (v : ArrState K → ℝ) (hqK : q (Fin.last K) = 0)
    (hv : ∀ x, v x = arrReward x - ρ + ∑ x', P.arrKernel q x x' * v x') :
    (∀ n, n < K → v (stateOf K n, true) = 1 + v (stateOf K (n + 1), false)) ∧
    (∀ n, n < K → (P.lam + P.tau (stateOf K (n + 1))) * v (stateOf K (n + 1), false) =
      -(P.lam * ρ) + P.tau (stateOf K (n + 1)) * v (stateOf K n, false) +
        P.lam * hfun q v (stateOf K (n + 1))) ∧
    v (stateOf K 0, false) = -ρ + hfun q v (stateOf K 0) := by
  have hl := hP.2.1
  have hv' : ∀ k y, v (k, y) = zr y - ρ + Wf P q v (postState k y) := by
    intro k y; rw [hv (k, y), sum_arrKernel_eq]; rfl
  have hpf : ∀ k : Fin (K + 1), postState k false = k := fun k => by simp [postState]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hpt : postState (stateOf K n) true = stateOf K (n + 1) := by
      ext; simp [postState, stateOf]; omega
    rw [hv', hv', hpt, hpf]; simp [zr]; ring
  · intro n hn
    have ht := tau_nonneg P hP (stateOf K (n + 1))
    rw [hv' (stateOf K (n + 1)), hv' (stateOf K n), hpf, hpf, stateOf_succ hn,
      Wf_succ P hP q v _ (by rw [stateOf_val hn.le]; exact hn)]
    have hne : P.lam + P.tau ⟨(stateOf K n : ℕ) + 1, by rw [stateOf_val hn.le]; omega⟩ ≠ 0 := by
      rw [← stateOf_succ hn]; positivity
    field_simp
    simp [zr]
    ring
  · rw [hv', hpf]
    have : stateOf K 0 = 0 := by ext; simp [stateOf]
    rw [this, Wf_zero P hP]; simp [zr]

end CRp

open Finset

namespace CRp
open InterferenceDecision InterferenceDecision.Platform
open scoped Matrix

variable {K : ℕ}

/-- Lemma A.1 (43)-(45) and `v(k,1) = 1 + v(k+1,0)` for any solution of Poisson's equation. -/
theorem recur (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (hq : BookingAssumption q)
    (ρ : ℝ) (v : ArrState K → ℝ)
    (hv : ∀ x, v x = arrReward x - ρ + ∑ x', P.arrKernel q x x' * v x') :
    v (stateOf K K, false) - v (stateOf K (K - 1), false) = -(P.lam * ρ) / P.tau (stateOf K K) ∧
    (∀ k : ℕ, 0 < k → k < K →
      v (stateOf K (k + 1), false) - v (stateOf K k, false) =
        (ρ - q (stateOf K k)) / q (stateOf K k) +
          P.tau (stateOf K k) / (P.lam * q (stateOf K k)) *
            (v (stateOf K k, false) - v (stateOf K (k - 1), false))) ∧
    v (stateOf K 1, false) - v (stateOf K 0, false) = (ρ - q (stateOf K 0)) / q (stateOf K 0) ∧
    ∀ k : ℕ, k < K → v (stateOf K k, true) = 1 + v (stateOf K (k + 1), false) := by
  obtain ⟨E1, E2, E3⟩ := lemmaA1_alg P hP q ρ v hq.2.1 hv
  have hK : 1 ≤ K := hP.1
  have hl := hP.2.1
  have hτ : ∀ n, 0 < n → n ≤ K → 0 < P.tau (stateOf K n) := by
    intro n hn hnK
    apply hP.2.2.2.2.2.1
    intro h; have := congrArg Fin.val h; rw [stateOf_val hnK] at this; simp at this; omega
  have hqp : ∀ n, n < K → 0 < q (stateOf K n) := fun n hn =>
    booking_pos hq _ (by rw [stateOf_val hn.le]; exact hn)
  refine ⟨?_, ?_, ?_, E1⟩
  · have e := E2 (K - 1) (by omega)
    rw [show K - 1 + 1 = K by omega] at e
    unfold hfun at e
    have hqK : q (stateOf K K) = 0 := by
      rw [show stateOf K K = Fin.last K by ext; simp [stateOf]]; exact hq.2.1
    rw [hqK] at e
    have ht := hτ K (by omega) le_rfl
    rw [eq_div_iff ht.ne']
    linear_combination e
  · intro k hk0 hkK
    have e := E2 (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at e
    unfold hfun at e
    have e1 := E1 k hkK
    have hp := hqp k hkK
    have ht := hτ k hk0 hkK.le
    have key : P.lam * q (stateOf K k) * (v (stateOf K (k + 1), false) - v (stateOf K k, false)) =
        P.tau (stateOf K k) * (v (stateOf K k, false) - v (stateOf K (k - 1), false)) +
          P.lam * (ρ - q (stateOf K k)) := by
      linear_combination (-1 : ℝ) * e + (-(P.lam * q (stateOf K k))) * e1
    have : (ρ - q (stateOf K k)) / q (stateOf K k) +
        P.tau (stateOf K k) / (P.lam * q (stateOf K k)) *
          (v (stateOf K k, false) - v (stateOf K (k - 1), false)) =
        (P.tau (stateOf K k) * (v (stateOf K k, false) - v (stateOf K (k - 1), false)) +
          P.lam * (ρ - q (stateOf K k))) / (P.lam * q (stateOf K k)) := by
      field_simp; ring
    rw [this, eq_div_iff (by positivity)]
    linarith
  · have e1 := E1 0 hK
    simp only [zero_add] at e1
    unfold hfun at E3
    have hp := hqp 0 hK
    have key : q (stateOf K 0) * (v (stateOf K 1, false) - v (stateOf K 0, false)) =
        ρ - q (stateOf K 0) := by
      linear_combination (-1 : ℝ) * E3 + (-(q (stateOf K 0))) * e1
    rw [eq_div_iff hp.ne']; linarith

lemma q_anti {q : Fin (K + 1) → ℝ} (hq : BookingAssumption q) {i j : ℕ} (h : i ≤ j) :
    q (stateOf K j) ≤ q (stateOf K i) := by
  apply hq.1.antitone
  rw [Fin.le_def]; simp [stateOf]; omega

lemma q_strict {q : Fin (K + 1) → ℝ} (hq : BookingAssumption q) {n : ℕ} (h : n < K) :
    q (stateOf K (n + 1)) < q (stateOf K n) := by
  apply hq.1
  rw [Fin.lt_def]; simp [stateOf]; omega

/-- `v(·, 0)` is strictly decreasing (proof of Theorem 5.3, p. 56). -/
theorem v_decr (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (hq : BookingAssumption q)
    (ρ : ℝ) (v : ArrState K → ℝ)
    (hv : ∀ x, v x = arrReward x - ρ + ∑ x', P.arrKernel q x x' * v x')
    (hρ0 : 0 < ρ) (hρ1 : ρ < q (stateOf K 0)) :
    ∀ n, n < K → v (stateOf K (n + 1), false) < v (stateOf K n, false) := by
  obtain ⟨ha, hb, hc, -⟩ := recur P hP q hq ρ v hv
  have hK : 1 ≤ K := hP.1
  have hl := hP.2.1
  have hτ : ∀ n, 0 < n → n ≤ K → 0 < P.tau (stateOf K n) := by
    intro n hn hnK
    apply hP.2.2.2.2.2.1
    intro h; have := congrArg Fin.val h; rw [stateOf_val hnK] at this; simp at this; omega
  have hqp : ∀ n, n < K → 0 < q (stateOf K n) := fun n hn =>
    booking_pos hq _ (by rw [stateOf_val hn.le]; exact hn)
  set V : ℕ → ℝ := fun n => v (stateOf K n, false) with hV
  -- forward induction
  have fwd : ∀ n, n < K → ρ ≤ q (stateOf K n) → V (n + 1) < V n := by
    intro n
    induction n with
    | zero =>
      intro _ _
      have := hc
      simp only [hV, zero_add]
      rw [← sub_neg, this]
      exact div_neg_of_neg_of_pos (by linarith) (hqp 0 hK)
    | succ n ih =>
      intro hn hρn
      have ih' := ih (by omega) (le_of_lt (lt_of_le_of_lt hρn (q_strict hq (by omega))))
      have e := hb (n + 1) (by omega) hn
      rw [show n + 1 - 1 = n by omega] at e
      simp only [hV] at ih' ⊢
      rw [← sub_neg, e]
      have hp := hqp (n + 1) hn
      have ht := hτ (n + 1) (by omega) hn.le
      have h1 : (ρ - q (stateOf K (n + 1))) / q (stateOf K (n + 1)) ≤ 0 := by
        rw [div_nonpos_iff]; right; exact ⟨by linarith, hp.le⟩
      have h2 : P.tau (stateOf K (n + 1)) / (P.lam * q (stateOf K (n + 1))) *
          (v (stateOf K (n + 1), false) - v (stateOf K n, false)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
  -- backward induction
  have bwd : ∀ k, k < K → q (stateOf K k) < ρ →
      ∀ t, t + k ≤ K - 1 → V (K - 1 - t + 1) < V (K - 1 - t) := by
    intro k hk hqk t
    induction t with
    | zero =>
      intro _
      simp only [hV, Nat.sub_zero, show K - 1 + 1 = K by omega]
      rw [← sub_neg, ha]
      have ht := hτ K (by omega) le_rfl
      exact div_neg_of_neg_of_pos (by nlinarith) ht
    | succ t ih =>
      intro ht'
      have ih' := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j = K - 1 - (t + 1) := ⟨_, rfl⟩
      rw [← hj]
      rw [show K - 1 - t = j + 1 by omega, show j + 1 + 1 = j + 2 by omega] at ih'
      have e := hb (j + 1) (by omega) (by omega)
      rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] at e
      simp only [hV] at ih' ⊢
      have hp := hqp (j + 1) (by omega)
      have hτj := hτ (j + 1) (by omega) (by omega)
      have hqj : q (stateOf K (j + 1)) ≤ ρ := le_of_lt (lt_of_le_of_lt (q_anti hq (by omega)) hqk)
      have h1 : 0 ≤ (ρ - q (stateOf K (j + 1))) / q (stateOf K (j + 1)) :=
        div_nonneg (by linarith) hp.le
      have hB : 0 < P.tau (stateOf K (j + 1)) / (P.lam * q (stateOf K (j + 1))) := by positivity
      by_contra hcon
      push Not at hcon
      have := mul_nonneg hB.le (sub_nonneg.2 hcon)
      linarith
  intro n hn
  by_cases h : ρ ≤ q (stateOf K n)
  · exact fwd n hn h
  · have := bwd n hn (lt_of_not_ge h) (K - 1 - n) (by omega)
    rwa [show K - 1 - (K - 1 - n) = n by omega] at this

theorem v_anti (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (hq : BookingAssumption q)
    (ρ : ℝ) (v : ArrState K → ℝ)
    (hv : ∀ x, v x = arrReward x - ρ + ∑ x', P.arrKernel q x x' * v x')
    (hρ0 : 0 < ρ) (hρ1 : ρ < q (stateOf K 0)) :
    ∀ i j, i ≤ j → j ≤ K → v (stateOf K j, false) ≤ v (stateOf K i, false) := by
  have hd := v_decr P hP q hq ρ v hv hρ0 hρ1
  intro i j
  induction j with
  | zero => intro h _; rw [show i = 0 by omega]
  | succ j ih =>
    intro hij hjK
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hd j (by omega)).le.trans (ih (by omega) (by omega))

/-- Facts about `ρ = ∑_k π(k) q(k)`. -/
lemma rho_facts (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ) (hq : BookingAssumption q) :
    0 < ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k ∧
    ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k < q (stateOf K 0) ∧
    ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k ≤ 1 := by
  obtain ⟨hpos, hsum⟩ := spec_q P hP q hq
  have hK : 1 ≤ K := hP.1
  have h0 : stateOf K 0 = 0 := by ext; simp [stateOf]
  rw [h0]
  refine ⟨?_, ?_, ?_⟩
  · apply sum_pos' (fun k _ => mul_nonneg (hpos k).le (booking_nonneg hq k))
    exact ⟨0, mem_univ _, mul_pos (hpos 0) (booking_pos hq 0 (by simp; omega))⟩
  · calc ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k
        < ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q 0 := by
          apply sum_lt_sum
          · intro k _
            exact mul_le_mul_of_nonneg_left (hq.1.antitone (Fin.zero_le _)) (hpos k).le
          · refine ⟨Fin.last K, mem_univ _, ?_⟩
            rw [hq.2.1]
            exact mul_lt_mul_of_pos_left (booking_pos hq 0 (by simp; omega)) (hpos _) |>.trans_eq'
              (by ring)
      _ = q 0 := by rw [← sum_mul, hsum, one_mul]
  · calc ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * q k
        ≤ ∑ k, ctmcStationary (fun k => P.lam * q k) P.tau k * 1 :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hq.2.2 k) (hpos k).le
      _ = 1 := by simp [hsum]

end CRp

open Finset

namespace CRp
open InterferenceDecision InterferenceDecision.Platform
open scoped Matrix

variable {K : ℕ}

theorem lemmaA1 {K : ℕ} (P : Platform K) (hP : P.Valid) (z : Bool) :
    P.vAt z K false - P.vAt z (K - 1) false = -(P.lam * P.rho z) / P.tau (stateOf K K) ∧
    (∀ k : ℕ, 0 < k → k < K →
      P.vAt z (k + 1) false - P.vAt z k false =
        (P.rho z - P.p z (stateOf K k)) / P.p z (stateOf K k) +
          P.tau (stateOf K k) / (P.lam * P.p z (stateOf K k)) *
            (P.vAt z k false - P.vAt z (k - 1) false)) ∧
    P.vAt z 1 false - P.vAt z 0 false = (P.rho z - P.p z (stateOf K 0)) / P.p z (stateOf K 0) ∧
    ∀ k : ℕ, k < K → P.vAt z k true = 1 + P.vAt z (k + 1) false :=
  recur P hP (P.p z) (booking_p P hP z) (P.rho z) (P.v z)
    (fun x => poisson_q P hP (P.p z) (booking_p P hP z) x)

theorem sigma_term {K : ℕ} (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a)
    (ha1 : a < 1) (k : Fin (K + 1)) (hk : (k : ℕ) < K) :
    (1 / (1 - a)) * ((P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k)) *
        (1 - P.rho false) ^ 2 * (P.p0 k * (P.tau (k + 1) / (P.lam + P.tau (k + 1)))) ≤
      P.sigmaUB a := by
  have hl := hP.2.1
  have hq : BookingAssumption (P.p false) := booking_p P hP false
  have hq1 : BookingAssumption (P.p true) := booking_p P hP true
  have hv : ∀ x, P.v false x = arrReward x - P.rho false +
      ∑ x', P.arrKernel (P.p false) x x' * P.v false x' :=
    fun x => poisson_q P hP (P.p false) hq x
  obtain ⟨hρ0, hρ1, hρ2⟩ := rho_facts P hP (P.p false) hq
  have hρle : P.rho false ≤ 1 := hρ2
  have hanti := v_anti P hP (P.p false) hq (P.rho false) (P.v false) hv hρ0 hρ1
  have hE1 := (recur P hP (P.p false) hq (P.rho false) (P.v false) hv).2.2.2
  -- experiment steady state
  have hqa_pos : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < P.qa a k := by
    intro k hk
    unfold Platform.qa
    have h0 := booking_pos hP.2.2.1 k hk
    have h1 := booking_pos hP.2.2.2.1 k hk
    nlinarith
  have hqa_le : ∀ k : Fin (K + 1), 0 ≤ P.qa a k ∧ P.qa a k ≤ 1 := by
    intro k
    unfold Platform.qa
    have h0 := booking_nonneg hP.2.2.1 k
    have h1 := booking_nonneg hP.2.2.2.1 k
    have h0' := hP.2.2.1.2.2 k
    have h1' := hP.2.2.2.1.2.2 k
    constructor <;> nlinarith
  have hpiA : ∀ k, 0 < P.piA a k :=
    (bd_ctmcStationary_spec (fun k => P.lam * P.qa a k) P.tau
      (fun k hk => mul_pos hl (hqa_pos k hk)) hP.2.2.2.2.2.1).1
  have hφa : ∀ x, 0 ≤ P.phiA a x := fun x =>
    mul_nonneg (hpiA _).le (bern_nonneg (hqa_le _).1 (hqa_le _).2 _)
  unfold sigmaUB
  set T1 := ∑ x, ∑ x', P.phiZ true x ^ 2 / P.phiA a x * P.arrP true x x' *
      (P.v true x' - P.v true x + arrReward x - P.rho true) ^ 2
  set T0 := ∑ x, ∑ x', P.phiZ false x ^ 2 / P.phiA a x * P.arrP false x x' *
      (P.v false x' - P.v false x + arrReward x - P.rho false) ^ 2 with hT0
  have hT1 : 0 ≤ 1 / a * T1 := mul_nonneg (by positivity)
    (sum_nonneg fun x _ => sum_nonneg fun x' _ => mul_nonneg (mul_nonneg
      (div_nonneg (sq_nonneg _) (hφa x)) (arrKernel_nonneg P hP _ hq1 x x')) (sq_nonneg _))
  -- the kernel mass of the states `k' ≤ k` from `k + 1`
  have hk1 : k + 1 = (⟨k + 1, by omega⟩ : Fin (K + 1)) := by
    ext; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  set c := P.tau (k + 1) / (P.lam + P.tau (k + 1)) with hc
  have hmass : ∑ k', (if k' ≤ k then P.interKernel (k + 1) k' else 0) = c := by
    have : ∀ k' : Fin (K + 1), (if k' ≤ k then P.interKernel (k + 1) k' else 0) =
        c * P.interKernel k k' := by
      intro k'
      rw [hc, hk1, kernel_succ P hP k hk]
      split_ifs with h1 h2
      · exfalso; rw [h2, Fin.le_def] at h1; simp at h1
      · ring
      all_goals first
        | (rw [kernel_gt P k k' (lt_of_not_ge h1)]; ring)
        | simp
    simp_rw [this, ← mul_sum, kernel_rowsum P hP, mul_one]
  have hp0 : ∀ j, P.p false j = P.p0 j := fun j => rfl
  have hpost : postState k true = k + 1 := by
    rw [hk1]; ext; simp [postState]; omega
  -- the inner sum at `x = (k, 1)`
  have hinner : (1 - P.rho false) ^ 2 * (P.p0 k * c) ≤
      ∑ x', P.arrP false (k, true) x' *
        (P.v false x' - P.v false (k, true) + arrReward (k, true) - P.rho false) ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc (1 - P.rho false) ^ 2 * (P.p0 k * c)
        = ∑ k', (if k' ≤ k then P.interKernel (k + 1) k' * P.p0 k * (1 - P.rho false) ^ 2
            else 0) := by
          rw [← hmass, mul_sum, mul_sum]; apply sum_congr rfl; intro k' _
          split_ifs <;> ring
      _ ≤ ∑ k', ∑ y', P.arrP false (k, true) (k', y') *
          (P.v false (k', y') - P.v false (k, true) + arrReward (k, true) - P.rho false) ^ 2 := by
          apply sum_le_sum; intro k' _
          rw [Fintype.sum_bool]
          have hfalse : 0 ≤ P.arrP false (k, true) (k', false) *
              (P.v false (k', false) - P.v false (k, true) + arrReward (k, true) -
                P.rho false) ^ 2 :=
            mul_nonneg (arrKernel_nonneg P hP _ hq _ _) (sq_nonneg _)
          split_ifs with hkk
          · have hM := kernel_nonneg P hP (k + 1) k'
            have hqk : P.p0 k ≤ P.p0 k' := hP.2.2.1.1.antitone hkk
            have hqk0 : 0 ≤ P.p0 k := booking_nonneg hP.2.2.1 k
            have hk'K : (k' : ℕ) < K := by rw [Fin.le_def] at hkk; omega
            -- D ≥ 1 - ρ
            have hD : 1 - P.rho false ≤ P.v false (k', true) - P.v false (k, true) +
                arrReward (k, true) - P.rho false := by
              have e1 := hE1 k' hk'K
              have e2 := hE1 k hk
              rw [stateOf_fin] at e1 e2
              rw [e1, e2]
              have := hanti ((k' : ℕ) + 1) ((k : ℕ) + 1) (by rw [Fin.le_def] at hkk; omega)
                (by omega)
              simp [arrReward, zr]
              linarith
            have hD2 : (1 - P.rho false) ^ 2 ≤ (P.v false (k', true) - P.v false (k, true) +
                arrReward (k, true) - P.rho false) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hD 2
            have hP0 : P.arrP false (k, true) (k', true) = P.interKernel (k + 1) k' * P.p0 k' := by
              show P.interKernel (postState k true) k' * bernPmf (P.p false k') true = _
              rw [hpost]; rfl
            rw [hP0]
            have : P.interKernel (k + 1) k' * P.p0 k * (1 - P.rho false) ^ 2 ≤
                P.interKernel (k + 1) k' * P.p0 k' * (P.v false (k', true) -
                  P.v false (k, true) + arrReward (k, true) - P.rho false) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hqk hM) hD2 (sq_nonneg _)
                (mul_nonneg hM (hqk0.trans hqk))
            linarith
          · have := mul_nonneg (arrKernel_nonneg P hP _ hq (k, true) (k', true)) (sq_nonneg
              (P.v false (k', true) - P.v false (k, true) + arrReward (k, true) - P.rho false))
            exact add_nonneg this hfalse
  have hcoef : P.phiZ false (k, true) ^ 2 / P.phiA a (k, true) =
      (P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k) := by
    simp [phiZ, phiA, arrPhi, bernPmf]; rfl
  have hcoef0 : 0 ≤ (P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k) := by
    rw [← hcoef]; exact div_nonneg (sq_nonneg _) (hφa _)
  have hT0 : (P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k) *
      ((1 - P.rho false) ^ 2 * (P.p0 k * c)) ≤ T0 := by
    calc _ ≤ (P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k) *
          ∑ x', P.arrP false (k, true) x' *
            (P.v false x' - P.v false (k, true) + arrReward (k, true) - P.rho false) ^ 2 :=
          mul_le_mul_of_nonneg_left hinner hcoef0
      _ = ∑ x', P.phiZ false (k, true) ^ 2 / P.phiA a (k, true) * P.arrP false (k, true) x' *
            (P.v false x' - P.v false (k, true) + arrReward (k, true) - P.rho false) ^ 2 := by
          rw [hcoef, mul_sum]; apply sum_congr rfl; intro x' _; ring
      _ ≤ T0 := by
          rw [hT0]
          apply single_le_sum (f := fun x => ∑ x', P.phiZ false x ^ 2 / P.phiA a x *
            P.arrP false x x' * (P.v false x' - P.v false x + arrReward x - P.rho false) ^ 2)
            (fun x _ => sum_nonneg fun x' _ => mul_nonneg (mul_nonneg
              (div_nonneg (sq_nonneg _) (hφa x)) (arrKernel_nonneg P hP _ hq x x'))
              (sq_nonneg _)) (mem_univ (k, true))
  have h1a : 0 < 1 / (1 - a) := by
    have : 0 < 1 - a := by linarith
    positivity
  calc 1 / (1 - a) * ((P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k)) *
        (1 - P.rho false) ^ 2 * (P.p0 k * c)
      = 1 / (1 - a) * ((P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k) *
        ((1 - P.rho false) ^ 2 * (P.p0 k * c))) := by ring
    _ ≤ 1 / (1 - a) * T0 := mul_le_mul_of_nonneg_left hT0 h1a.le
    _ ≤ 1 / a * T1 + 1 / (1 - a) * T0 := by linarith

end CRp

open InterferenceDecision

theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (z : Bool) :
    P.vAt z K false - P.vAt z (K - 1) false = -(P.lam * P.rho z) / P.tau (stateOf K K) ∧
    (∀ k : ℕ, 0 < k → k < K →
      P.vAt z (k + 1) false - P.vAt z k false =
        (P.rho z - P.p z (stateOf K k)) / P.p z (stateOf K k) +
          P.tau (stateOf K k) / (P.lam * P.p z (stateOf K k)) *
            (P.vAt z k false - P.vAt z (k - 1) false)) ∧
    P.vAt z 1 false - P.vAt z 0 false = (P.rho z - P.p z (stateOf K 0)) / P.p z (stateOf K 0) ∧
    ∀ k : ℕ, k < K → P.vAt z k true = 1 + P.vAt z (k + 1) false :=
  CRp.lemmaA1 P hP z
