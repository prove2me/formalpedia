-- Prove2me | solution 1 for OracleDistill.theorem_1b
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:42:39.194074+00:00
-- url     : https://prove2.me/submissions/4a7336cc-bc1c-432b-9708-8622d5aa3659

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol
import Theorems.hex_ae.hex_ac.Thm_OracleDistill_corollary_19_1
import Theorems.hex_8b.hex_75.Thm_OracleDistill_corollary_19_2
import Theorems.hex_96.hex_7d.Thm_OracleDistill_lemma_20

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W42B

lemma H2_cont : Continuous H2 := by
  unfold H2; exact Real.binEntropy_continuous.div_const _

lemma H2_zero : H2 0 = 0 := by unfold H2; simp

lemma H2_nonneg (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ H2 α := by
  unfold H2
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_pos (by norm_num)).le

lemma H2_pos (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : 0 < H2 x :=
  div_pos (Real.binEntropy_pos h0 h1) (Real.log_pos (by norm_num))

lemma H2_half : H2 (1 / 2) = 1 := by
  unfold H2
  rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- Generic: the supremum of `{α ∈ (0, a] : g α ≤ γ}` for a continuous `g` with `g 0 = 0 < γ`
is a positive element of the set. -/
lemma sup_props (g : ℝ → ℝ) (hg : Continuous g) (hg0 : g 0 = 0) (γ : ℝ) (hγ : 0 < γ) (a : ℝ)
    (ha : 0 < a) (S : Set ℝ) (hS : S = {α : ℝ | α ∈ Set.Ioc 0 a ∧ g α ≤ γ}) :
    0 < sSup S ∧ sSup S ≤ a ∧ g (sSup S) ≤ γ := by
  -- nonempty: small α
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), g y < γ := hg.continuousAt.eventually (gt_mem_nhds (by rw [hg0]; exact hγ))
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp hev
  set y := min (ε / 2) a with hy
  have hy0 : 0 < y := lt_min (by linarith) ha
  have hyS : y ∈ S := by
    rw [hS]
    refine ⟨⟨hy0, min_le_right _ _⟩, (hε ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hy0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hne : S.Nonempty := ⟨y, hyS⟩
  have hbdd : BddAbove S := ⟨a, fun x hx => by rw [hS] at hx; exact hx.1.2⟩
  have hpos : 0 < sSup S := lt_of_lt_of_le hy0 (le_csSup hbdd hyS)
  have hle : sSup S ≤ a := csSup_le hne (fun x hx => by rw [hS] at hx; exact hx.1.2)
  have hcl : IsClosed {x : ℝ | g x ≤ γ} := isClosed_le hg continuous_const
  have hsub : S ⊆ {x : ℝ | g x ≤ γ} := fun x hx => by rw [hS] at hx; exact hx.2
  have hmem := closure_minimal hsub hcl (csSup_mem_closure hne hbdd)
  exact ⟨hpos, hle, hmem⟩

lemma alpha3_props (γ : ℝ) (hγ0 : 0 < γ) :
    0 < alpha3 γ ∧ alpha3 γ ≤ 4 / 25 ∧ H2 (alpha3 γ) + 2 * alpha3 γ ≤ γ := by
  have := sup_props (fun α => H2 α + 2 * α) (H2_cont.add (continuous_const.mul continuous_id))
    (by simp [H2_zero]) γ hγ0 (4 / 25) (by norm_num) _ rfl
  exact this

lemma alpha2_props (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < alpha2 γ ∧ alpha2 γ < 1 / 4 ∧ H2 (2 * alpha2 γ) ≤ γ := by
  -- compare with the set over (0, 1/4]
  set S := {α : ℝ | α ∈ Set.Ioo 0 (1 / 4) ∧ H2 (2 * α) ≤ γ} with hSdef
  set S' := {α : ℝ | α ∈ Set.Ioc 0 (1 / 4) ∧ H2 (2 * α) ≤ γ} with hS'def
  have hSS' : S = S' := by
    ext α
    simp only [hSdef, hS'def, Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
      intro h; rw [h] at h3
      rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, H2_half] at h3
      linarith
  have hp := sup_props (fun α => H2 (2 * α)) (H2_cont.comp (continuous_const.mul continuous_id))
    (by simp [H2_zero]) γ hγ0 (1 / 4) (by norm_num) S' rfl
  have hα2 : alpha2 γ = sSup S' := by
    show sSup S = sSup S'
    rw [hSS']
  rw [hα2]
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, lt_of_le_of_ne h2 ?_, h3⟩
  intro h
  rw [h, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, H2_half] at h3
  linarith

lemma decayRate_nonneg (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ)
    (hν : decayRate ϵ = (ν : EReal)) : 0 ≤ ν := by
  have h : (0 : EReal) ≤ decayRate ϵ := by
    unfold decayRate
    refine Filter.le_limsup_of_frequently_le ?_
    apply Filter.Frequently.of_forall
    intro n
    apply EReal.coe_nonneg.mpr
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.logb_nonneg (by norm_num)
    rw [one_div, one_le_inv₀ (hϵ n).1]
    exact (hϵ n).2.le
  rw [hν] at h
  exact EReal.coe_nonneg.mp h

lemma coef_eq (p : ℝ) (hp : p < 3 / 4) :
    16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 = 48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 := by
  have h1 : (3 - 4 * p) ≠ 0 := by intro h; linarith
  have h2 : (1 - 2 * (2 * p / 3)) ≠ 0 := by intro h; linarith
  field_simp
  ring

lemma xi_one : AdmissibleXi (fun _ => (1 : ℝ)) := by
  refine ⟨fun n => le_refl _, ?_⟩
  simp

theorem main1b (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1)
    (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < pth γ ν) :
    0 < pth γ ν ∧
    ((∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ ord : List (Bits n), AdmissibleOrder n (Nat.floor ((1 / 2 - alpha3 γ) * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c3Seed n (alpha3 γ) (fun _ => 1)) ord p (ϵ n) (iidDepolOracle p f) -
            boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c3Seed n (alpha3 γ) (fun _ => 1))) (m n) (ϵ n) ≤
        2 * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (12 * (m n) / ϵ n))) ∨
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ ord : List (Bits n), AdmissibleOrder n n ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c2Seed n (Nat.floor (alpha2 γ * n))) ord p (ϵ n)
            (iidDepolOracle p f) - boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c2Seed n (Nat.floor (alpha2 γ * n)))) (m n) (ϵ n) ≤
        2 * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (12 * (m n) / ϵ n)))) := by
  have hν0 := decayRate_nonneg ϵ hϵ ν hν
  obtain ⟨h3a, h3b, h3c⟩ := alpha3_props γ hγ0
  obtain ⟨h2a, h2b, h2c⟩ := alpha2_props γ hγ0 hγ1
  -- positivity of p2th via Lemma 20
  have hH2 : 0 < H2 (2 * alpha2 γ) := H2_pos _ (by linarith) (by linarith)
  have hcond2 : (0 < alpha2 γ ∧ alpha2 γ < 1 ∧ (1 : ℝ) ≤ 1 / 2) ∨
      (0 < alpha2 γ ∧ alpha2 γ ≤ 1 / 2 ∧ (1 : ℝ) = 1 ∧
        2 * H2 (2 * alpha2 γ) - 1 < H2 (2 * alpha2 γ) + ν) := by
    right; refine ⟨h2a, by linarith, rfl, by linarith⟩
  obtain ⟨-, hthr2, -, -⟩ := lemma_20 (alpha2 γ) 1 (H2 (2 * alpha2 γ)) (2 * H2 (2 * alpha2 γ)) ν
    hH2 (by linarith) hν0 hcond2
  have hp2pos : 0 < p2th (alpha2 γ) 1 ν := hthr2.1
  have hpth : 0 < pth γ ν := lt_of_lt_of_le hp2pos (le_max_right _ _)
  refine ⟨hpth, ?_⟩
  have hp34 : p < 3 / 4 := by
    -- both thresholds are below 3/4; p < max of them
    have h2lt : p2th (alpha2 γ) 1 ν < 3 / 4 := hthr2.2
    by_cases hc : p < p3th (alpha3 γ) (1 / 2 - alpha3 γ) ν
    · have hcond3 : (0 < alpha3 γ ∧ alpha3 γ < 1 / 2 - alpha3 γ ∧ 1 / 2 - alpha3 γ ≤ 1 / 2) ∨
          (0 < alpha3 γ ∧ alpha3 γ ≤ 1 / 2 ∧ 1 / 2 - alpha3 γ = 1 ∧
            6 * alpha3 γ + alpha3 γ ^ 2 + H2 (2 * alpha3 γ) - 1 < H2 (alpha3 γ) + 2 * alpha3 γ + ν) :=
        Or.inl ⟨h3a, by linarith, by linarith⟩
      have hh3 : 0 < H2 (alpha3 γ) + 2 * alpha3 γ := by
        have := H2_nonneg (alpha3 γ) h3a.le (by linarith); linarith
      have hB3 : 0 ≤ 6 * alpha3 γ + alpha3 γ ^ 2 + H2 (2 * alpha3 γ) := by
        have := H2_nonneg (2 * alpha3 γ) (by linarith) (by linarith); positivity
      obtain ⟨-, hthr3, -, -⟩ := lemma_20 (alpha3 γ) (1 / 2 - alpha3 γ) (H2 (alpha3 γ) + 2 * alpha3 γ)
        (6 * alpha3 γ + alpha3 γ ^ 2 + H2 (2 * alpha3 γ)) ν hh3 hB3 hν0 hcond3
      exact lt_trans hc hthr3.2
    · have : p < p2th (alpha2 γ) 1 ν := by
        unfold pth at hp
        rcases lt_max_iff.mp hp with h | h
        · exact absurd h hc
        · exact h
      linarith
  have hcoef := coef_eq p hp34
  by_cases hc : p < p3th (alpha3 γ) (1 / 2 - alpha3 γ) ν
  · -- Construction 3
    left
    obtain ⟨⟨n₀, hn₀⟩, -, -⟩ := corollary_19_1 (alpha3 γ) (1 / 2 - alpha3 γ) h3a h3b (by linarith)
      (le_refl _) ϵ hϵ ν hν m hm1 hm (fun _ => 1) xi_one p hp0 hc
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨hdist, hL⟩ := hn₀ n hn
    refine ⟨hdist, ?_⟩
    rw [hL]
    apply Nat.mul_le_mul_left
    apply Nat.ceil_mono
    rw [hcoef, div_one, mul_one]
    have hlog : 0 ≤ Real.log (12 * (m n) / ϵ n) := by
      apply Real.log_nonneg
      have hm' : (1 : ℝ) ≤ m n := by exact_mod_cast hm1 n
      rw [le_div_iff₀ (hϵ n).1]
      nlinarith [(hϵ n).2]
    have hc0 : 0 ≤ 48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 := by
      have : 0 ≤ 9 - 4 * p := by linarith
      positivity
    have hpow : (2 : ℝ) ^ ((n : ℝ) * (H2 (alpha3 γ) + 2 * alpha3 γ)) ≤ (2 : ℝ) ^ ((n : ℝ) * γ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left h3c (Nat.cast_nonneg n))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc0) hlog
  · -- Construction 2
    right
    have hp2 : p < p2th (alpha2 γ) 1 ν := by
      unfold pth at hp
      rcases lt_max_iff.mp hp with h | h
      · exact absurd h hc
      · exact h
    obtain ⟨⟨n₀, hn₀⟩, -, -⟩ := corollary_19_2 (alpha2 γ) 1 h2a (by linarith) (Or.inr ⟨rfl, h2b⟩)
      ϵ hϵ ν hν m hm1 hm p hp0 hp2
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨hdist, hL⟩ := hn₀ n hn
    refine ⟨fun ord hord f => ?_, ?_⟩
    · have hfl : Nat.floor ((1 : ℝ) * n) = n := by simp
      exact hdist ord (by rw [hfl]; exact hord) f
    · refine le_trans hL ?_
      apply Nat.mul_le_mul_left
      apply Nat.ceil_mono
      rw [hcoef]
      have hlog : 0 ≤ Real.log (12 * (m n) / ϵ n) := by
        apply Real.log_nonneg
        have hm' : (1 : ℝ) ≤ m n := by exact_mod_cast hm1 n
        rw [le_div_iff₀ (hϵ n).1]
        nlinarith [(hϵ n).2]
      have hc0 : 0 ≤ 48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 := by
        have : 0 ≤ 9 - 4 * p := by linarith
        positivity
      have hpow : (2 : ℝ) ^ ((n : ℝ) * H2 (2 * alpha2 γ)) ≤ (2 : ℝ) ^ ((n : ℝ) * γ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left h2c (Nat.cast_nonneg n))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc0) hlog

end W42B

/-- **Theorem 1b** (Distillation of Boolean oracles under i.i.d. depolarizing noise;
arXiv:2609.31596v1, Theorem 1b, p. 13). For any constant overhead exponent `γ ∈ (0, 1)`, any
precision `ϵ = ϵ(n) ∈ (0, 1)` with finite decay rate `ν = limsup (1/n) log₂(1/ϵ)`, any number `m` of
response qubits with `log₂ m = o(n)`, and any constant per-qubit error rate `p < p_th(γ, ν)`, the
two-stage protocol, with its parameters set from `p`, distills `Õ^iid_F` into `O_F` with precision
`ϵ` for all sufficiently large `n`, with query complexity at most
`T_OD = 2⌈(48(9 − 4p)/(3 − 4p)²) N^γ ln(12m/ϵ)⌉` (33). The threshold is positive for every such `γ`
and `ν` and equals `p_th(γ, ν)` of Eq. (34).
The protocol (proof, PDF 59): Construction 3 at `α^(3)` with `ξ = 1` and `r_seq = ⌊(1/2 − α^(3))n⌋`,
or Construction 2 at `α^(2)` with `r_seq = n`; sequential recovery (any admissible order),
`L = ⌈L₀⌉` of (C34), `w* = ηL/2`, `T_OD = 2L`. Encoded: `p ≥ 0`, `ν` real, `m(n) ≥ 1`. -/
theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1)
    (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < pth γ ν) :
    0 < pth γ ν ∧
    ((∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ ord : List (Bits n), AdmissibleOrder n (Nat.floor ((1 / 2 - alpha3 γ) * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c3Seed n (alpha3 γ) (fun _ => 1)) ord p (ϵ n) (iidDepolOracle p f) -
            boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c3Seed n (alpha3 γ) (fun _ => 1))) (m n) (ϵ n) ≤
        2 * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (12 * (m n) / ϵ n))) ∨
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ ord : List (Bits n), AdmissibleOrder n n ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c2Seed n (Nat.floor (alpha2 γ * n))) ord p (ϵ n)
            (iidDepolOracle p f) - boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c2Seed n (Nat.floor (alpha2 γ * n)))) (m n) (ϵ n) ≤
        2 * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (12 * (m n) / ϵ n)))) :=
  W42B.main1b γ hγ0 hγ1 ϵ hϵ ν hν m hm1 hm p hp0 hp
