-- Prove2me | solution 1 for SmallSecretLWE.Classical.observation_4_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:10:30.856625+00:00
-- url     : https://prove2.me/submissions/be11d029-2cfa-479a-bdb2-fe8af0f008d4

import Mathlib
import Definitions.hex_a4.hex_b6.Def_SmallSecretLWE_Classical_Digraph

open scoped Classical

namespace SmallSecretLWE.Classical.Obs46

open MultiDigraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : MultiDigraph V E)

lemma walkVtx_cons_succ (w : V) {T : ℕ} (e : E) (p : Fin T → E) (j : Fin (T + 1)) :
    G.walkVtx w (Fin.cons e p : Fin (T + 1) → E) j.succ = G.walkVtx (G.tgt e) p j := by
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

lemma walkVtx_cons_zero (w : V) {T : ℕ} (e : E) (p : Fin T → E) :
    G.walkVtx w (Fin.cons e p : Fin (T + 1) → E) 0 = w := rfl

lemma isWalk_cons (w : V) {T : ℕ} (e : E) (p : Fin T → E) :
    G.IsWalk w (Fin.cons e p : Fin (T + 1) → E) ↔ G.src e = w ∧ G.IsWalk (G.tgt e) p := by
  unfold IsWalk
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, walkVtx_cons_zero]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  rw [← Fin.succ_castSucc, walkVtx_cons_succ]

lemma walkProb_cons (w : V) {T : ℕ} (e : E) (p : Fin T → E) :
    G.walkProb w (Fin.cons e p : Fin (T + 1) → E) =
      if G.src e = w then 1 / (G.outDeg w : ℝ) * G.walkProb (G.tgt e) p else 0 := by
  unfold walkProb
  rw [isWalk_cons]
  by_cases h1 : G.src e = w
  · by_cases h2 : G.IsWalk (G.tgt e) p
    · simp [h1, h2, Fin.prod_univ_succ, mul_comm]
    · simp [h1, h2]
  · simp [h1]

lemma sum_cons {T : ℕ} (g : (Fin (T + 1) → E) → ℝ) :
    ∑ p, g p = ∑ e, ∑ p : Fin T → E, g (Fin.cons e p) := by
  rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => E)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Summing `1/outDeg w` over the edges leaving `w`. -/
lemma sum_src_inv (w : V) (hw : 0 < G.outDeg w) :
    ∑ e, (if G.src e = w then 1 / (G.outDeg w : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : ((G.outDeg w : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  unfold outDeg at this ⊢
  field_simp

lemma outDeg_pos_of_tgt (hG : ∀ v, G.inDeg v = G.outDeg v) (e : E) : 0 < G.outDeg (G.tgt e) := by
  rw [← hG]
  unfold inDeg
  exact Finset.card_pos.mpr ⟨e, by simp⟩

/-- The walk law from a vertex with an outgoing edge has total mass 1. -/
lemma mass_eq_one (hG : ∀ v, G.inDeg v = G.outDeg v) (T : ℕ) :
    ∀ w, 0 < G.outDeg w → ∑ p : Fin T → E, G.walkProb w p = 1 := by
  induction T with
  | zero =>
    intro w _
    simp [walkProb, IsWalk]
  | succ T ih =>
    intro w hw
    rw [sum_cons]
    rw [← sum_src_inv G w hw]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp_rw [walkProb_cons]
    split_ifs with h
    · rw [← Finset.mul_sum, ih _ (outDeg_pos_of_tgt G hG e), mul_one]
    · simp

/-- The mass at `v` at time `t` of the walk with start law `ν`. -/
noncomputable def Q (v : V) (T : ℕ) (t : Fin (T + 1)) : ℝ :=
  ∑ w₀, G.nu w₀ * ∑ p : Fin T → E, (if G.walkVtx w₀ p t = v then G.walkProb w₀ p else 0)

lemma Q_zero (hG : ∀ v, G.inDeg v = G.outDeg v) (v : V) (T : ℕ) : Q G v T 0 = G.nu v := by
  unfold Q
  have h0 : ∀ w (p : Fin T → E), G.walkVtx w p 0 = w := fun _ _ => rfl
  simp_rw [h0]
  rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  rcases Nat.eq_zero_or_pos (G.outDeg v) with h | h
  · simp [nu, h]
  · rw [mass_eq_one G hG T v h, mul_one]

lemma Q_succ (hG : ∀ v, G.inDeg v = G.outDeg v) (v : V) (T : ℕ) (t : Fin (T + 1)) :
    Q G v (T + 1) t.succ = Q G v T t := by
  set F : V → ℝ := fun u =>
    ∑ p : Fin T → E, (if G.walkVtx u p t = v then G.walkProb u p else 0) with hF
  have lhs : Q G v (T + 1) t.succ = ∑ e, F (G.tgt e) / Fintype.card E := by
    unfold Q
    simp_rw [sum_cons, walkVtx_cons_succ, walkProb_cons, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hpos : 0 < G.outDeg (G.src e) := Finset.card_pos.mpr ⟨e, by simp⟩
    have hne : ((G.outDeg (G.src e) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Finset.sum_eq_single (G.src e)]
    · rw [hF]
      simp only [if_true, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · unfold nu; field_simp
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [Ne.symm hb]
    · simp
  have rhs : Q G v T t = ∑ e, F (G.tgt e) / Fintype.card E := by
    unfold Q
    simp_rw [nu, ← hG, inDeg, Finset.card_filter, Nat.cast_sum]
    simp_rw [Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (G.tgt e)]
    · simp [hF, div_eq_inv_mul]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [lhs, rhs]

lemma Q_eq (hG : ∀ v, G.inDeg v = G.outDeg v) (v : V) :
    ∀ (T : ℕ) (t : Fin (T + 1)), Q G v T t = G.nu v := by
  intro T t
  induction T with
  | zero => rw [Fin.fin_one_eq_zero t]; exact Q_zero G hG v 0
  | succ T ih =>
    refine Fin.cases ?_ (fun s => ?_) t
    · exact Q_zero G hG v _
    · rw [Q_succ G hG]; exact ih s

end SmallSecretLWE.Classical.Obs46

open SmallSecretLWE.Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : MultiDigraph V E)
    (hG : ∀ v, G.inDeg v = G.outDeg v) (T : ℕ) (t : Fin (T + 1)) (ht : 1 ≤ t.val) (v : V) :
    ∑ w₀, G.nu w₀ * ∑ p : Fin T → E, (if G.walkVtx w₀ p t = v then G.walkProb w₀ p else 0) =
      G.nu v :=
  Obs46.Q_eq G hG v T t
