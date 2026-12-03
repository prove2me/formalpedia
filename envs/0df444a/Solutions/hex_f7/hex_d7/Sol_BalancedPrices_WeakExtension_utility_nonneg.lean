-- Prove2me | solution 1 for BalancedPrices.WeakExtension.utility_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:04.680814+00:00
-- url     : https://prove2.me/submissions/938b76b4-23f4-4275-a83f-4dbf43030ccb

import Definitions.hex_4e.hex_39.Def_BalancedPrices_Extension_Mechanism

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory BalancedPrices.Extension
open scoped ENNReal


theorem solution
    {n : ℕ} {X V : Fin n → Type*}
    [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSingletonClass (V i)] [∀ i, Countable (V i)]
    (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)]
    (nul : BalancedPrices.Extension.Outcome X) (F : Set (BalancedPrices.Extension.Outcome X)) (hF : BalancedPrices.Extension.DownClosed nul F)
    (val : ∀ i, V i → X i → ℝ) (hval : ∀ i w xi, 0 ≤ val i w xi ∧ val i w xi ≤ 1)
    (hnF : nul ∈ F)
    (pv : (∀ i, V i) → BalancedPrices.Extension.PriceRule X)
    (hrule : ∀ w, BalancedPrices.Extension.IsPricingRule F (pv w))
    (hnull : ∀ w i y, y ∈ F → pv w i (nul i) y = 0)
    (δ : ℝ) (hδ : 0 < δ)
    (choice : ∀ i, V i → BalancedPrices.Extension.Outcome X → X i)
    (hchoice : BalancedPrices.Extension.IsUtilMax F val (fun i xi y => ENNReal.ofReal δ * BalancedPrices.Extension.expPrice μ pv i xi y) choice) :
    ∀ v i, 0 ≤ BalancedPrices.Extension.utility nul val (fun i xi y => ENNReal.ofReal δ * BalancedPrices.Extension.expPrice μ pv i xi y) choice v i := by
  classical
  let q : PriceRule X :=
    fun i xi y => ENNReal.ofReal δ * expPrice μ pv i xi y
  have hδe : ENNReal.ofReal δ ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hδ)
  have hqrule : IsPricingRule F q := by
    intro i xi y hy hbad
    have hpv : expPrice μ pv i xi y = ⊤ := by
      unfold expPrice
      have hall : (fun w => pv w i xi y) = (fun _ => (⊤ : ℝ≥0∞)) := by
        funext w
        exact hrule w i xi y hy hbad
      rw [hall]
      simp
    change ENNReal.ofReal δ * expPrice μ pv i xi y = ⊤
    simp [hpv, hδe]
  have hqnull : ∀ i y, y ∈ F → q i (nul i) y = 0 := by
    intro i y hy
    have hpv : expPrice μ pv i (nul i) y = 0 := by
      unfold expPrice
      have hall : (fun w => pv w i (nul i) y) = (fun _ => (0 : ℝ≥0∞)) := by
        funext w
        exact hnull w i y hy
      rw [hall]
      simp
    change ENNReal.ofReal δ * expPrice μ pv i (nul i) y = 0
    simp [hpv]
  intro v i
  let x : Outcome X := run nul choice v
  let prefixState : ℕ → Outcome X :=
    fun k j => if j.val < k then x j else nul j
  have hprefixState : ∀ k, k ≤ n → prefixState k ∈ F := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa [prefixState] using hnF
    | succ k ih =>
      intro hk
      have hklt : k < n := Nat.lt_of_succ_le hk
      let a : Fin n := ⟨k, hklt⟩
      have hprev : prefixState k ∈ F := ih (Nat.le_of_succ_le hk)
      have hrun : x a = choice a (v a) (prefixState k) := by
        change run nul choice v a = _
        rw [run] <;> rfl
      have hpart : prefixState (k + 1) = Function.update (prefixState k) a (x a) := by
        funext j
        by_cases hja : j = a
        · subst j
          simp [prefixState, a]
        · have hval : j.val ≠ k := by
            intro h
            apply hja
            exact Fin.ext h
          have hlt : j.val < k + 1 ↔ j.val < k := by omega
          simp [prefixState, Function.update, hja, hlt]
      rw [hpart, hrun]
      by_contra hbad
      exact (hchoice a (v a) (prefixState k) hprev).1
        (hqrule a (choice a (v a) (prefixState k)) (prefixState k) hprev hbad)
  have hp : prefixState i.val ∈ F := hprefixState i.val (Nat.le_of_lt i.isLt)
  have hpre : prefixState i.val = pre nul x i := by
    funext j
    simp only [prefixState, pre, restrictTo, Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl
  have hrun : x i = choice i (v i) (prefixState i.val) := by
    change run nul choice v i = _
    rw [run] <;> rfl
  have hzero := hqnull i (prefixState i.val) hp
  have hmax := (hchoice i (v i) (prefixState i.val) hp).2 (nul i)
    (by change q i (nul i) (prefixState i.val) ≠ ⊤; rw [hzero]; exact ENNReal.zero_ne_top)
  change val i (v i) (nul i) - (q i (nul i) (prefixState i.val)).toReal ≤
    val i (v i) (choice i (v i) (prefixState i.val)) -
      (q i (choice i (v i) (prefixState i.val)) (prefixState i.val)).toReal at hmax
  rw [hzero, ENNReal.toReal_zero, sub_zero] at hmax
  change 0 ≤ val i (v i) (x i) - (q i (x i) (pre nul x i)).toReal
  rw [← hpre, hrun]
  exact (hval i (v i) (nul i)).1.trans hmax


