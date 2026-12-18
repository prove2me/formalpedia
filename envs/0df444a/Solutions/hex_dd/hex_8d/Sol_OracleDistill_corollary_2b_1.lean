-- Prove2me | solution 1 for OracleDistill.corollary_2b_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:15:10.457946+00:00
-- url     : https://prove2.me/submissions/6844ecfd-7daa-445d-b000-9458942d3c62

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_db.hex_56.Thm_OracleDistill_theorem_2b

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable


namespace C2B1

lemma grover_ne {n : ℕ} (x y z : Bits n) (hxy : x ≠ y) :
    groverFun x z ≠ groverFun y z ↔ (z = x ∨ z = y) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    apply h
    funext i
    simp [groverFun, hc.1, hc.2]
  · rintro (rfl | rfl)
    · intro h
      have := congrFun h 0
      simp [groverFun, hxy] at this
    · intro h
      have := congrFun h 0
      simp [groverFun, Ne.symm hxy] at this

/-- Flip the first bit. -/
def nb {n : ℕ} (hn : 1 ≤ n) (x : Bits n) : Bits n :=
  fun i => if i = ⟨0, hn⟩ then !(x i) else x i

lemma nb_ne {n : ℕ} (hn : 1 ≤ n) (x : Bits n) : nb hn x ≠ x := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp [nb] at this

lemma nb_nb {n : ℕ} (hn : 1 ≤ n) (x : Bits n) : nb hn (nb hn x) = x := by
  funext i
  unfold nb
  split_ifs <;> simp

lemma nb_eq_iff {n : ℕ} (hn : 1 ≤ n) (x z : Bits n) : z = nb hn x ↔ x = nb hn z := by
  constructor
  · rintro rfl; rw [nb_nb]
  · rintro rfl; rw [nb_nb]

/-- Uniform weights on the pairs `(f_x, f_{x ⊕ e₁})`. -/
noncomputable def mu {n : ℕ} (hn : 1 ≤ n) (fg : (Bits n → Bits 1) × (Bits n → Bits 1)) : ℝ :=
  1 / (2 : ℝ) ^ n * ∑ x : Bits n, if (groverFun x, groverFun (nb hn x)) = fg then 1 else 0

lemma card_bits (n : ℕ) : (Fintype.card (Bits n) : ℝ) = (2 : ℝ) ^ n := by
  simp [Fintype.card_fun, Fintype.card_bool]

lemma mu_weights {n : ℕ} (hn : 1 ≤ n) : IsPairWeights (groverSet n) (mu hn) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fg
    unfold mu
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  · intro fg hfg
    unfold mu at hfg
    obtain ⟨x, -, hx⟩ : ∃ x ∈ Finset.univ, (if (groverFun x, groverFun (nb hn x)) = fg then (1 : ℝ) else 0) ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hfg
      rw [Finset.sum_eq_zero (fun x hx => hc x hx), mul_zero]
    have hx' : (groverFun x, groverFun (nb hn x)) = fg := by
      by_contra h; exact hx (if_neg h)
    subst hx'
    refine ⟨⟨x, rfl⟩, ⟨nb hn x, rfl⟩, ?_⟩
    intro h
    simp only at h
    have := (grover_ne x (nb hn x) x (Ne.symm (nb_ne hn x))).mpr (Or.inl rfl)
    exact this (congrFun h x)
  · unfold mu
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [card_bits]
    field_simp

lemma lz_eq {n : ℕ} (hn : 1 ≤ n) (z : Bits n) : lz (mu hn) z = 2 / (2 : ℝ) ^ n := by
  unfold lz mu
  have h1 : ∀ fg : (Bits n → Bits 1) × (Bits n → Bits 1),
      1 / (2 : ℝ) ^ n * (∑ x : Bits n, if (groverFun x, groverFun (nb hn x)) = fg then (1 : ℝ) else 0) *
        (if fg.1 z ≠ fg.2 z then 1 else 0) =
      1 / (2 : ℝ) ^ n * ∑ x : Bits n, (if (groverFun x, groverFun (nb hn x)) = fg then
        (if groverFun x z ≠ groverFun (nb hn x) z then (1 : ℝ) else 0) else 0) := by
    intro fg
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    split_ifs with h1 h2 h3 h3 <;> first | rfl | (subst h1; simp_all) | simp
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : ∀ x : Bits n, (if groverFun x z ≠ groverFun (nb hn x) z then (1 : ℝ) else 0) =
      if x = z ∨ x = nb hn z then 1 else 0 := by
    intro x
    have hiff := grover_ne x (nb hn x) z (Ne.symm (nb_ne hn x))
    have hiff2 : (z = x ∨ z = nb hn x) ↔ (x = z ∨ x = nb hn z) := by
      constructor
      · rintro (h | h)
        · left; exact h.symm
        · right; exact (nb_eq_iff hn x z).mp h
      · rintro (h | h)
        · left; exact h.symm
        · right; exact (nb_eq_iff hn x z).mpr h
    by_cases hc : x = z ∨ x = nb hn z
    · rw [if_pos hc, if_pos (hiff.mpr (hiff2.mpr hc))]
    · rw [if_neg hc, if_neg (fun h => hc (hiff2.mp (hiff.mp h)))]
  simp_rw [h2]
  have h3 : ∑ x : Bits n, (if x = z ∨ x = nb hn z then (1 : ℝ) else 0) = 2 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun x : Bits n => x = z ∨ x = nb hn z) = {z, nb hn z} := by
      ext x; simp
    rw [this, Finset.card_pair (Ne.symm (nb_ne hn z))]
    norm_num
  rw [h3]
  ring

end C2B1

/-- **Corollary 2b.1** (Lower bound for distilling Grover oracles with label-independent KL matrices;
arXiv:2609.31596v1, Corollary 2b.1, p. 89). Any OD protocol as in Theorem 2b that distills the family
of ideal Grover oracles `O_{F_G}` into itself has query complexity `T_OD = Ω(M_r)`.
(One universal constant; `n ≥ 1` so that `|F_G| ≥ 2`; purified ancilla.) -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ), 1 ≤ n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (groverSet n) ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ groverSet n, KLC r (Q.preProj f t) (C t)) →
        c * (Mr n r : ℝ) ≤ T := by
  obtain ⟨c₀, hc₀, h2b⟩ := theorem_2b
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro n r hn ϵ hϵ A _ _ T Q hD hC
  have hne : ∃ f ∈ groverSet n, ∃ g ∈ groverSet n, f ≠ g := by
    refine ⟨groverFun (fun _ => false), ⟨_, rfl⟩, groverFun (C2B1.nb hn (fun _ => false)), ⟨_, rfl⟩, ?_⟩
    intro h
    have := (C2B1.grover_ne (fun _ => false) (C2B1.nb hn (fun _ => false)) (fun _ => false)
      (Ne.symm (C2B1.nb_ne hn _))).mpr (Or.inl rfl)
    exact this (congrFun h _)
  have h := h2b n 1 r (groverSet n) hne (C2B1.mu hn) (C2B1.mu_weights hn) ϵ hϵ T Q hD hC
  have hsup : (⨆ z : Bits n, lz (C2B1.mu hn) z) = 2 / (2 : ℝ) ^ n := by
    simp_rw [C2B1.lz_eq hn]
    exact ciSup_const
  rw [hsup] at h
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have e : (Mr n r : ℝ) / ((2 : ℝ) ^ n * (2 / (2 : ℝ) ^ n)) = (Mr n r : ℝ) / 2 := by
    field_simp
  rw [e] at h
  linarith
