-- Prove2me | solution 1 for LowTempGlauber.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:08:33.921672+00:00
-- url     : https://prove2.me/submissions/9fa97c96-e07a-45a3-a203-d87ae5a2b988

import Mathlib
import Definitions.hex_d3.hex_e7.Def_LowTempGlauber_ChainLayer

section
namespace LowTempGlauber.Dev.L5

abbrev Cube (k : ℕ) := Fin k → Bool

def flipc {k : ℕ} (σ : Cube k) (i : Fin k) : Cube k := Function.update σ i (!σ i)

theorem sumCons {k : ℕ} (F : Cube (k+1) → ℝ) :
    ∑ σ, F σ = ∑ τ : Cube k, F (Fin.cons true τ) + ∑ τ : Cube k, F (Fin.cons false τ) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem flip_zero {k : ℕ} (b : Bool) (τ : Cube k) :
    flipc (Fin.cons b τ : Cube (k+1)) 0 = Fin.cons (!b) τ := by
  simp [flipc, Fin.update_cons_zero]

theorem flip_succ {k : ℕ} (b : Bool) (τ : Cube k) (i : Fin k) :
    flipc (Fin.cons b τ : Cube (k+1)) i.succ = Fin.cons b (flipc τ i) := by
  simp [flipc, Fin.cons_update]

theorem key : ∀ (k : ℕ) (g : Cube k → ℝ),
    (2:ℝ)^k * ∑ σ, g σ ^ 2 - (∑ σ, g σ) ^ 2 ≤
      ((2:ℝ)^k / 4) * ∑ i : Fin k, ∑ σ, (g σ - g (flipc σ i)) ^ 2 := by
  intro k
  induction k with
  | zero => intro g; simp
  | succ k ih =>
    intro g
    set a : Cube k → ℝ := fun τ => g (Fin.cons true τ) with ha
    set c : Cube k → ℝ := fun τ => g (Fin.cons false τ) with hc
    have h1 := ih a
    have h2 := ih c
    have hS : ∑ σ, g σ = ∑ τ, a τ + ∑ τ, c τ := sumCons g
    have hQ : ∑ σ, g σ ^ 2 = ∑ τ, a τ ^ 2 + ∑ τ, c τ ^ 2 := sumCons (fun σ => g σ ^ 2)
    have hR : ∑ i : Fin (k+1), ∑ σ, (g σ - g (flipc σ i)) ^ 2 =
        2 * ∑ τ, (a τ - c τ) ^ 2 +
          (∑ i : Fin k, ∑ τ, (a τ - a (flipc τ i)) ^ 2 + ∑ i : Fin k, ∑ τ, (c τ - c (flipc τ i)) ^ 2) := by
      rw [Fin.sum_univ_succ]
      have e0 : ∑ σ, (g σ - g (flipc σ 0)) ^ 2 = 2 * ∑ τ, (a τ - c τ) ^ 2 := by
        rw [sumCons]
        simp only [flip_zero, Bool.not_true, Bool.not_false, ha, hc]
        have : ∑ τ : Cube k, (g (Fin.cons false τ) - g (Fin.cons true τ)) ^ 2
            = ∑ τ : Cube k, (g (Fin.cons true τ) - g (Fin.cons false τ)) ^ 2 :=
          Finset.sum_congr rfl (fun τ _ => by ring)
        rw [this]; ring
      have es : ∀ i : Fin k, ∑ σ, (g σ - g (flipc σ i.succ)) ^ 2 =
          ∑ τ, (a τ - a (flipc τ i)) ^ 2 + ∑ τ, (c τ - c (flipc τ i)) ^ 2 := by
        intro i
        rw [sumCons]
        simp only [flip_succ, ha, hc]
      rw [e0, Finset.sum_congr rfl (fun i _ => es i), Finset.sum_add_distrib]
    have hCS : (∑ τ, a τ - ∑ τ, c τ) ^ 2 ≤ (2:ℝ)^k * ∑ τ, (a τ - c τ) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Cube k))) (f := fun τ => a τ - c τ)
      simp only [Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at this
      simpa using this
    rw [hS, hQ, hR]
    have hp : (2:ℝ)^(k+1) = 2 * 2^k := by ring
    rw [hp]
    nlinarith [h1, h2, hCS]

theorem var_eq {k : ℕ} (g : Cube k → ℝ) :
    variance (fun _ => (1 : ℝ) / 2 ^ k) g =
      ((2:ℝ)^k * ∑ σ, g σ ^ 2 - (∑ σ, g σ) ^ 2) / ((2:ℝ)^k)^2 := by
  have hN : (2:ℝ)^k ≠ 0 := by positivity
  have hc : (Finset.univ : Finset (Cube k)).card = 2^k := by simp
  have e : ∑ x : Cube k, ∑ y : Cube k, (g x - g y) ^ 2 =
      2 * ((2:ℝ)^k * ∑ σ, g σ ^ 2 - (∑ σ, g σ) ^ 2) := by
    have : ∀ x y : Cube k, (g x - g y) ^ 2 = g x ^ 2 - 2 * (g x * g y) + g y ^ 2 := fun x y => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, hc, nsmul_eq_mul]
    push_cast
    ring
  unfold variance
  have : ∀ x y : Cube k, (1 / (2:ℝ) ^ k) * (1 / (2:ℝ) ^ k) * (g x - g y) ^ 2 =
      (1 / ((2:ℝ)^k)^2) * (g x - g y) ^ 2 := fun x y => by field_simp
  simp only [this, ← Finset.mul_sum, e]
  field_simp

theorem le_osc {k : ℕ} (g : Cube k → ℝ) (x y : Cube k) : (g x - g y) ^ 2 ≤ osc g ^ 2 := by
  have hb : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  have hb' : BddBelow (Set.range g) := (Set.finite_range g).bddBelow
  have h1 : g x ≤ ⨆ z, g z := le_ciSup hb x
  have h2 : g y ≤ ⨆ z, g z := le_ciSup hb y
  have h3 : ⨅ z, g z ≤ g x := ciInf_le hb' x
  have h4 : ⨅ z, g z ≤ g y := ciInf_le hb' y
  unfold LowTempGlauber.osc
  apply sq_le_sq'  <;> linarith

end LowTempGlauber.Dev.L5

namespace LowTempGlauber

theorem chk_lemma_5 (k : ℕ) (B : Finset (Fin k → Bool)) (g : (Fin k → Bool) → ℝ) :
    variance (fun _ => (1 : ℝ) / 2 ^ k) g ≤
      (1 / 4) * ∑ σ : Fin k → Bool, (1 / 2 ^ k : ℝ) *
          (if σ ∉ B then ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2 else 0) +
        (k : ℝ) * ((B.card : ℝ) / 2 ^ k) / 4 * osc g ^ 2 := by
  classical
  have hN : (0:ℝ) < (2:ℝ)^k := by positivity
  rw [Dev.L5.var_eq]
  have hk := Dev.L5.key k g
  set T := ∑ i : Fin k, ∑ σ, (g σ - g (Dev.L5.flipc σ i)) ^ 2 with hT
  have hT' : T = ∑ σ : Fin k → Bool, ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2 := by
    rw [hT, Finset.sum_comm]; rfl
  have hsplit : T = ∑ σ : Fin k → Bool, (if σ ∉ B then ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2 else 0)
      + ∑ σ ∈ B, ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2 := by
    rw [hT', ← Finset.sum_add_sum_compl B, add_comm]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext σ; simp
  set T1 := ∑ σ : Fin k → Bool, (if σ ∉ B then ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2 else 0) with hT1
  have hB : ∑ σ ∈ B, ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2 ≤ (B.card : ℝ) * ((k : ℝ) * osc g ^ 2) := by
    calc _ ≤ ∑ σ ∈ B, ((k : ℝ) * osc g ^ 2) := by
          apply Finset.sum_le_sum
          intro σ _
          calc _ ≤ ∑ i : Fin k, osc g ^ 2 := Finset.sum_le_sum (fun i _ => Dev.L5.le_osc g _ _)
            _ = _ := by simp
      _ = _ := by simp
  have hmain : ((2:ℝ)^k * ∑ σ, g σ ^ 2 - (∑ σ, g σ) ^ 2) / ((2:ℝ)^k)^2 ≤ T / (4 * (2:ℝ)^k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hk, hN]
  have hrhs : (1 / 4) * ∑ σ : Fin k → Bool, (1 / 2 ^ k : ℝ) *
          (if σ ∉ B then ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2 else 0) +
        (k : ℝ) * ((B.card : ℝ) / 2 ^ k) / 4 * osc g ^ 2 = T1 / (4 * 2^k) + (k : ℝ) * ((B.card : ℝ) / 2 ^ k) / 4 * osc g ^ 2 := by
    rw [← Finset.mul_sum, ← hT1]; field_simp
  rw [hrhs]
  refine hmain.trans ?_
  rw [hsplit, add_div]
  have : (∑ σ ∈ B, ∑ i : Fin k, (g σ - g (Function.update σ i (!σ i))) ^ 2) / (4 * 2^k) ≤ (k : ℝ) * ((B.card : ℝ) / 2 ^ k) / 4 * osc g ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (k : ℝ) * ((B.card : ℝ) / 2 ^ k) / 4 * osc g ^ 2 * (4 * 2 ^ k) = (B.card : ℝ) * ((k : ℝ) * osc g ^ 2) := by
      field_simp
    rw [this]; exact hB
  linarith

end LowTempGlauber
end

theorem solution : type_of% @LowTempGlauber.chk_lemma_5 := @LowTempGlauber.chk_lemma_5
