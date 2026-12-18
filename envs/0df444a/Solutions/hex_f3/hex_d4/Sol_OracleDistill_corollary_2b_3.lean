-- Prove2me | solution 1 for OracleDistill.corollary_2b_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:15:10.459469+00:00
-- url     : https://prove2.me/submissions/a0c4e467-f972-442e-9b73-39e5afbc5a81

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


namespace C2B3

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

lemma nb_e0 {n : ℕ} (hn : 1 ≤ n) (x : Bits n) : nb hn x ⟨0, hn⟩ = !(x ⟨0, hn⟩) := by
  simp [nb]

/-- The first-bit function `f₀(z) = z₁`. -/
def f0 {n : ℕ} (hn : 1 ≤ n) : Bits n → Bits 1 := fun z _ => z ⟨0, hn⟩

/-- `f₀` with the values at `x` and `x̄` exchanged. -/
def gx {n : ℕ} (hn : 1 ≤ n) (x : Bits n) : Bits n → Bits 1 :=
  fun z => f0 hn (Equiv.swap x (nb hn x) z)

lemma card_comp_perm {n : ℕ} (σ : Equiv.Perm (Bits n)) (p : Bits n → Prop) [DecidablePred p] :
    (Finset.univ.filter fun z => p (σ z)).card = (Finset.univ.filter p).card := by
  apply Finset.card_bij (fun z _ => σ z)
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
  · intro a _ b _ h; exact σ.injective h
  · intro b hb
    refine ⟨σ.symm b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    simpa using hb

/-- The bit flip as an involutive equivalence. -/
def nbEquiv {n : ℕ} (hn : 1 ≤ n) : Bits n ≃ Bits n :=
  ⟨nb hn, nb hn, nb_nb hn, nb_nb hn⟩

lemma f0_balanced {n : ℕ} (hn : 1 ≤ n) : f0 hn ∈ balancedSet n := by
  show 2 * (Finset.univ.filter fun x : Bits n => f0 hn x 0 = true).card = 2 ^ n
  set S := (Finset.univ.filter fun x : Bits n => f0 hn x 0 = true) with hS
  have h1 : S.card = Sᶜ.card := by
    apply Finset.card_equiv (nbEquiv hn)
    intro z
    rw [Finset.mem_compl, hS, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    show z ⟨0, hn⟩ = true ↔ ¬ (nb hn z ⟨0, hn⟩ = true)
    rw [nb_e0]
    cases z ⟨0, hn⟩ <;> simp
  have h2 := Finset.card_add_card_compl S
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  omega

lemma gx_balanced {n : ℕ} (hn : 1 ≤ n) (x : Bits n) : gx hn x ∈ balancedSet n := by
  show 2 * (Finset.univ.filter fun z : Bits n => gx hn x z 0 = true).card = 2 ^ n
  have hb := f0_balanced hn
  have key : (Finset.univ.filter fun z : Bits n => gx hn x z 0 = true).card =
      (Finset.univ.filter fun z : Bits n => f0 hn z 0 = true).card := by
    apply Finset.card_equiv (Equiv.swap x (nb hn x))
    intro z
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  rw [key]
  exact hb

lemma diff_iff {n : ℕ} (hn : 1 ≤ n) (x z : Bits n) :
    f0 hn z ≠ gx hn x z ↔ (z = x ∨ z = nb hn x) := by
  have hne : x ≠ nb hn x := Ne.symm (nb_ne hn x)
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    apply h
    simp only [gx]
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
  · rintro (rfl | rfl)
    · simp only [gx, Equiv.swap_apply_left]
      intro h
      have := congrFun h 0
      simp only [f0] at this
      rw [nb_e0] at this
      cases hz : z ⟨0, hn⟩ <;> simp_all
    · simp only [gx, Equiv.swap_apply_right]
      intro h
      have := congrFun h 0
      simp only [f0] at this
      rw [nb_e0] at this
      cases hz : x ⟨0, hn⟩ <;> simp_all

noncomputable def mu {n : ℕ} (hn : 1 ≤ n) (fg : (Bits n → Bits 1) × (Bits n → Bits 1)) : ℝ :=
  1 / (2 : ℝ) ^ n * ∑ x : Bits n, if (f0 hn, gx hn x) = fg then 1 else 0

lemma card_bits (n : ℕ) : (Fintype.card (Bits n) : ℝ) = (2 : ℝ) ^ n := by
  simp [Fintype.card_fun, Fintype.card_bool]

lemma mu_weights {n : ℕ} (hn : 1 ≤ n) : IsPairWeights (balancedSet n) (mu hn) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fg
    unfold mu
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  · intro fg hfg
    unfold mu at hfg
    obtain ⟨x, -, hx⟩ : ∃ x ∈ Finset.univ, (if (f0 hn, gx hn x) = fg then (1 : ℝ) else 0) ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hfg
      rw [Finset.sum_eq_zero (fun x hx => hc x hx), mul_zero]
    have hx' : (f0 hn, gx hn x) = fg := by
      by_contra h; exact hx (if_neg h)
    subst hx'
    refine ⟨f0_balanced hn, gx_balanced hn x, ?_⟩
    intro h
    simp only at h
    exact (diff_iff hn x x).mpr (Or.inl rfl) (congrFun h x)
  · unfold mu
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [card_bits]
    field_simp

lemma lz_eq {n : ℕ} (hn : 1 ≤ n) (z : Bits n) : lz (mu hn) z = 2 / (2 : ℝ) ^ n := by
  unfold lz mu
  have h1 : ∀ fg : (Bits n → Bits 1) × (Bits n → Bits 1),
      1 / (2 : ℝ) ^ n * (∑ x : Bits n, if (f0 hn, gx hn x) = fg then (1 : ℝ) else 0) *
        (if fg.1 z ≠ fg.2 z then 1 else 0) =
      1 / (2 : ℝ) ^ n * ∑ x : Bits n, (if (f0 hn, gx hn x) = fg then
        (if f0 hn z ≠ gx hn x z then (1 : ℝ) else 0) else 0) := by
    intro fg
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    split_ifs with h1 h2 h3 h3 <;> first | rfl | (subst h1; simp_all) | simp
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : ∀ x : Bits n, (if f0 hn z ≠ gx hn x z then (1 : ℝ) else 0) =
      if x = z ∨ x = nb hn z then 1 else 0 := by
    intro x
    have hiff := diff_iff hn x z
    have hiff2 : (z = x ∨ z = nb hn x) ↔ (x = z ∨ x = nb hn z) := by
      constructor
      · rintro (h | h)
        · left; exact h.symm
        · right; rw [h, nb_nb]
      · rintro (h | h)
        · left; exact h.symm
        · right; rw [h, nb_nb]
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

end C2B3

/-- **Corollary 2b.3** (Lower bound for distilling balanced oracles with label-independent KL
matrices; arXiv:2609.31596v1, Corollary 2b.3, p. 89). Let `F_B ⊂ F` be the set of balanced
functions, `|f^{−1}(1)| = N/2`. Any OD protocol as in Theorem 2b that distills `O_{F_B}` into itself
has query complexity `T_OD = Ω(M_r)`.
(One universal constant; `n ≥ 1`; one response qubit; purified ancilla.) -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ), 1 ≤ n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (balancedSet n) ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ balancedSet n, KLC r (Q.preProj f t) (C t)) →
        c * (Mr n r : ℝ) ≤ T := by
  obtain ⟨c₀, hc₀, h2b⟩ := theorem_2b
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro n r hn ϵ hϵ A _ _ T Q hD hC
  have hne : ∃ f ∈ balancedSet n, ∃ g ∈ balancedSet n, f ≠ g := by
    refine ⟨C2B3.f0 hn, C2B3.f0_balanced hn, C2B3.gx hn (fun _ => false),
      C2B3.gx_balanced hn _, ?_⟩
    intro h
    exact (C2B3.diff_iff hn (fun _ => false) (fun _ => false)).mpr (Or.inl rfl) (congrFun h _)
  have h := h2b n 1 r (balancedSet n) hne (C2B3.mu hn) (C2B3.mu_weights hn) ϵ hϵ T Q hD hC
  have hsup : (⨆ z : Bits n, lz (C2B3.mu hn) z) = 2 / (2 : ℝ) ^ n := by
    simp_rw [C2B3.lz_eq hn]
    exact ciSup_const
  rw [hsup] at h
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have e : (Mr n r : ℝ) / ((2 : ℝ) ^ n * (2 / (2 : ℝ) ^ n)) = (Mr n r : ℝ) / 2 := by
    field_simp
  rw [e] at h
  linarith
