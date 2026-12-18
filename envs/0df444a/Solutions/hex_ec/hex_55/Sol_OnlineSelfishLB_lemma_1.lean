-- Prove2me | solution 1 for OnlineSelfishLB.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:49.669942+00:00
-- url     : https://prove2.me/submissions/260e590c-093e-4098-9294-ccc199d46b71

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

open OnlineSelfishLB

/-- The expected load of machine `i` when it reports speed `1/u`, as a function of the
"cost per unit" `u`. -/
noncomputable def lemma1_L {m n : ℕ} (A : OnlineAlg m) (b : Fin m → ℝ) (p : Fin n → ℝ)
    (i : Fin m) (u : ℝ) : ℝ :=
  expLoad A (Function.update b i (1 / u)) p i

/-- Archer–Tardos payments in cost space: `P(c) = c L(c) - ∫_1^c L`, `c = 1/b_i`. -/
noncomputable def lemma1_pay {m : ℕ} (A : OnlineAlg m) : MachinePay m :=
  fun b _n p i =>
    (1 / b i) * lemma1_L A b p i (1 / b i) - ∫ u in (1 : ℝ)..(1 / b i), lemma1_L A b p i u

theorem solution {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) :
    MachineImplementable A ↔ MachineMonotone A := by
  constructor
  · rintro ⟨pay, hpay⟩
    intro n p hp b hb i σ σ' hσ hσσ'
    have hσ' : 0 < σ' := lt_of_lt_of_le hσ hσσ'
    set b1 := Function.update b i σ with hb1
    set b2 := Function.update b i σ' with hb2
    have hb1pos : ∀ k, 0 < b1 k := by
      intro k; by_cases hk : k = i
      · subst hk; simp [b1, hσ]
      · simp [b1, hk, hb k]
    have hb2pos : ∀ k, 0 < b2 k := by
      intro k; by_cases hk : k = i
      · subst hk; simp [b2, hσ']
      · simp [b2, hk, hb k]
    have h1 := hpay n p hp b1 hb1pos i σ' hσ'
    have h2 := hpay n p hp b2 hb2pos i σ hσ
    have e1 : Function.update b1 i σ' = b2 := by simp [b1, b2]
    have e2 : Function.update b2 i σ = b1 := by simp [b1, b2]
    have v1 : b1 i = σ := by simp [b1]
    have v2 : b2 i = σ' := by simp [b2]
    rw [e1, v1] at h1
    rw [e2, v2] at h2
    unfold machineUtility at h1 h2
    rcases eq_or_lt_of_le hσσ' with heq | hlt
    · subst heq; exact le_refl _
    · -- add the two incentive constraints
      have key : 0 ≤ (expLoad A b2 p i - expLoad A b1 p i) * (1 / σ - 1 / σ') := by
        have : expLoad A b2 p i / σ' - expLoad A b1 p i / σ' ≤ pay b2 n p i - pay b1 n p i := by
          linarith
        have : pay b2 n p i - pay b1 n p i ≤ expLoad A b2 p i / σ - expLoad A b1 p i / σ := by
          linarith
        have : expLoad A b2 p i / σ' - expLoad A b1 p i / σ'
            ≤ expLoad A b2 p i / σ - expLoad A b1 p i / σ := by linarith
        have : (expLoad A b2 p i - expLoad A b1 p i) * (1 / σ - 1 / σ') =
            (expLoad A b2 p i / σ - expLoad A b1 p i / σ) -
              (expLoad A b2 p i / σ' - expLoad A b1 p i / σ') := by ring
        linarith
      have hpos : 0 < 1 / σ - 1 / σ' := by
        rw [sub_pos]; exact one_div_lt_one_div_of_lt hσ hlt
      have := nonneg_of_mul_nonneg_left key hpos
      linarith
  · intro hmono
    refine ⟨lemma1_pay A, ?_⟩
    intro n p hp b hb i σ' hσ'
    -- the load function is antitone on (0, ∞)
    set L := lemma1_L A b p i with hL
    have hanti : AntitoneOn L (Set.Ioi 0) := by
      intro u hu u' hu' huu'
      simp only [Set.mem_Ioi] at hu hu'
      have := hmono n p hp b hb i (1 / u') (1 / u) (by positivity)
        (one_div_le_one_div_of_le hu huu')
      simpa [L, lemma1_L] using this
    have hint : ∀ a c : ℝ, 0 < a → 0 < c → IntervalIntegrable L MeasureTheory.volume a c := by
      intro a c ha hc
      apply AntitoneOn.intervalIntegrable
      apply hanti.mono
      intro x hx
      rcases Set.mem_uIcc.mp hx with h | h
      · exact lt_of_lt_of_le ha h.1
      · exact lt_of_lt_of_le hc h.1
    -- payments for both worlds are expressed through the same `L`
    have hLb' : lemma1_L A (Function.update b i σ') p i = L := by
      funext u; simp [L, lemma1_L]
    set c := 1 / b i with hc
    set c' := 1 / σ' with hc'
    have hcpos : 0 < c := by have := hb i; positivity
    have hc'pos : 0 < c' := by positivity
    have hloadb : expLoad A b p i = L c := by
      simp only [L, lemma1_L, c]
      congr 1
      rw [one_div_one_div]; simp
    have hloadb' : expLoad A (Function.update b i σ') p i = L c' := by
      simp only [L, lemma1_L, c']
      congr 1
      rw [one_div_one_div]
    have hpay_b : lemma1_pay A b n p i = c * L c - ∫ u in (1 : ℝ)..c, L u := rfl
    have hpay_b' : lemma1_pay A (Function.update b i σ') n p i
        = c' * L c' - ∫ u in (1 : ℝ)..c', L u := by
      unfold lemma1_pay; rw [hLb']; simp [c']
    unfold machineUtility
    rw [hpay_b, hpay_b', hloadb, hloadb']
    have hsplit : (∫ u in (1 : ℝ)..c', L u) - ∫ u in (1 : ℝ)..c, L u = ∫ u in c..c', L u :=
      intervalIntegral.integral_interval_sub_left (hint 1 c' one_pos hc'pos)
        (hint 1 c one_pos hcpos)
    have hdiv : ∀ x : ℝ, x / b i = c * x := by intro x; simp [c]; ring
    rw [hdiv, hdiv]
    -- reduce to `(c' - c) L(c') ≤ ∫_c^{c'} L`
    suffices h : (c' - c) * L c' ≤ ∫ u in c..c', L u by
      nlinarith [hsplit, h]
    rcases le_total c c' with hcc | hcc
    · have : ∫ u in c..c', L c' ≤ ∫ u in c..c', L u := by
        apply intervalIntegral.integral_mono_on hcc intervalIntegrable_const (hint c c' hcpos hc'pos)
        intro x hx
        exact hanti (lt_of_lt_of_le hcpos hx.1) hc'pos hx.2
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    · have : ∫ u in c'..c, L u ≤ ∫ u in c'..c, L c' := by
        apply intervalIntegral.integral_mono_on hcc (hint c' c hc'pos hcpos) intervalIntegrable_const
        intro x hx
        exact hanti hc'pos (lt_of_lt_of_le hc'pos hx.1) hx.1
      rw [intervalIntegral.integral_symm]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
