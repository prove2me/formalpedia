-- Prove2me | solution 1 for SqueezeSense.theorem_49
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T22:12:58.187588+00:00
-- url     : https://prove2.me/submissions/c82ecba8-97ed-4522-a63e-fb7c093c4f1b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified
import Definitions.hex_28.hex_97.Def_SqueezeSense_Meas
import Theorems.hex_9f.hex_79.Thm_SqueezeSense_lemma_22
import Theorems.hex_d0.hex_4f.Thm_SqueezeSense_lemma_24_meas
import Theorems.hex_c2.hex_29.Thm_SqueezeSense_lemma_48

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense


lemma UTree.Valid.mono {S S' tEnd : ℝ} (hSS : S ≤ S') :
    ∀ (U : UTree) (t : ℝ), U.Valid S tEnd t → U.Valid S' tEnd t := by
  intro U
  induction U with
  | leaf => intro t h; simpa [UTree.Valid] using h
  | coin next ih =>
      intro t h y
      exact ih y t (h y)
  | exp d a b next ih =>
      intro t h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, h4.elim (fun hh => Or.inl (le_trans hh hSS)) Or.inr,
        fun y => ih y (t + d) (h5 y)⟩

lemma TTree.Valid.mono {S S' : ℝ} (hSS : S ≤ S') :
    ∀ (B : TTree) (tEnd t : ℕ), B.Valid S tEnd t → B.Valid S' tEnd t := by
  intro B
  induction B with
  | leaf => intro tEnd t h; simpa [TTree.Valid] using h
  | coin next ih =>
      intro tEnd t h y
      exact ih y tEnd t (h y)
  | cond2 τ a b next ih =>
      intro tEnd t h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, h4.elim (fun hh => Or.inl (le_trans hh hSS)) Or.inr,
        fun y => ih y tEnd (t + τ) (h5 y)⟩
  | unit U next ih =>
      intro tEnd t h
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, UTree.Valid.mono hSS U _ h2, fun ys => ih ys tEnd (t + 1) (h3 ys)⟩

lemma FTree.Valid.mono {T : ℕ} {α : Type} {S S' : ℝ} (hSS : S ≤ S') :
    ∀ (F : FTree T α) (n k : ℕ), F.Valid S n k → F.Valid S' n k := by
  intro F
  induction F with
  | stop a => intro n k h; simpa [FTree.Valid] using h
  | coin next ih =>
      intro n k h y
      exact ih y n k (h y)
  | cond3 τ a b next ih =>
      intro n k h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, h4.elim (fun hh => Or.inl (le_trans hh hSS)) Or.inr,
        fun y => ih y n (k + τ) (h5 y)⟩
  | block B next ih =>
      intro n k h
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, TTree.Valid.mono hSS B _ _ h2, fun l => ih l n (k + 1) (h3 l)⟩

/-- `S'` is at most `⌈S'/T⌉₊ * T`: the sensing time fits in the number of blocks used. -/
lemma le_ceil_mul {T : ℕ} (hT : 1 ≤ T) (S' : ℝ) :
    S' ≤ ((⌈S' / T⌉₊ * T : ℕ) : ℝ) := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have h1 : S' / T ≤ (⌈S' / T⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : S' / T * T ≤ (⌈S' / T⌉₊ : ℝ) * T :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt hTpos)
  rw [div_mul_cancel₀ _ (ne_of_gt hTpos)] at h2
  calc S' ≤ (⌈S' / T⌉₊ : ℝ) * T := h2
    _ = ((⌈S' / T⌉₊ * T : ℕ) : ℝ) := by push_cast; ring

/-- Ceiling arithmetic: equal ceilings and a positive number of blocks give `T (n - 1) ≤ S`. -/
lemma ceil_arith {T : ℕ} (hT : 1 ≤ T) {S S' : ℝ} (h : ⌈S' / T⌉ = ⌈S / T⌉)
    (hn : ⌈S' / T⌉₊ ≠ 0) :
    (T : ℝ) * ((⌈S' / T⌉₊ : ℝ) - 1) ≤ S := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hSceil : ⌈S / T⌉₊ = ⌈S' / T⌉₊ := by
    rw [← Int.ceil_toNat, ← Int.ceil_toNat, h]
  have h1 : ((⌈S' / T⌉₊ - 1 : ℕ) : ℝ) < S / T :=
    ((Nat.ceil_eq_iff hn).mp hSceil).1
  have h2 : ((⌈S' / T⌉₊ - 1 : ℕ) : ℝ) * T < S := by
    have := mul_lt_mul_of_pos_right h1 hTpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hTpos)] at this
  have h3 : (1:ℕ) ≤ ⌈S' / T⌉₊ := Nat.one_le_iff_ne_zero.mpr hn
  have h4 : ((⌈S' / T⌉₊ : ℝ) - 1) = ((⌈S' / T⌉₊ - 1 : ℕ) : ℝ) := by
    push_cast [h3]
    ring
  rw [h4]
  linarith [h2]




/-! ### Bookkeeping around `fInt` -/

lemma iterInt_congr {X : Type} (I : (X → ENNReal) → ENNReal) (n : ℕ) {f g : List X → ENNReal}
    (h : ∀ l, f l = g l) : iterInt I n f = iterInt I n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
      simp only [iterInt]
      congr 1
      funext x
      exact ih (fun l => h (x :: l))

lemma intList_congr {X : Type} (I : (X → ENNReal) → ENNReal) {f g : List X → ENNReal}
    (h : ∀ l, f l = g l) : intList I f = intList I g := by
  simp only [intList]
  exact tsum_congr fun n => iterInt_congr I n h

lemma fInt_congr {f g : List FOut → ENNReal} (h : ∀ l, f l = g l) : fInt f = fInt g :=
  intList_congr _ h

/-- Reading a reward given by the indicator of a set through a Boolean good-set. -/
lemma FTree.ansVal_indicator {T : ℕ} {α : Type} (F : FTree T α) (good : Set α) (goodb : α → Bool)
    (hgood : ∀ a, goodb a = true ↔ a ∈ good) (l : List FOut) :
    F.ansVal (good.indicator 1) l = F.ansInd goodb l := by
  unfold FTree.ansVal FTree.ansInd
  cases h : F.ans l with
  | none => simp
  | some a =>
      by_cases hb : goodb a = true
      · have hmem : a ∈ good := (hgood a).mp hb
        simp [hb, Set.indicator_of_mem hmem]
      · have hmem : a ∉ good := fun hc => hb ((hgood a).mpr hc)
        simp [hb, Set.indicator_of_notMem hmem]

/-! ### The transfer, modulo the exchange of the coefficient integral with `fInt` -/

/-- **Transfer step with the analytic input named.**  If `F` simulates `G` in the sense of
`lemma_24` (`hG`) and the coefficient integral exchanges with `fInt` (`hswap`), then the success
probability of `G` against the block law `blockSignal T q` and the answer set `good` equals the
`FTree` success probability with the corresponding Boolean good-set. -/
theorem succProb_eq_success_of_swap {T : ℕ} {α : Type} (z : ℝ) (q : ProbabilityMeasure (Fin T → ℝ))
    (F : FTree T α) (G : GTree α)
    (hG : ∀ (m : ℕ → ℝ) (g : α → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : α → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l) ∂(blockSignal T q)) *
          F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T q))
    (good : Set α) (goodb : α → Bool) (hgood : ∀ a, goodb a = true ↔ a ∈ good) :
    success G stepSig (blockSignal T q) good = F.succProb (vz z) q goodb := by
  rw [success]
  have hcongr : (∫⁻ m, G.acc (stepSig m) (good.indicator 1) 0 ∂(blockSignal T q)) =
      ∫⁻ m, fInt (fun l =>
        ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal (good.indicator 1) l)
        ∂(blockSignal T q) :=
    lintegral_congr fun m => (hG m (good.indicator 1)).symm
  rw [hcongr, ← hswap (good.indicator 1), FTree.succProb]
  refine fInt_congr fun l => ?_
  simp only [FTree.leafLaw]
  rw [FTree.ansVal_indicator F good goodb hgood l]

/-! ### The two problem instances -/

/-- Learning Parity (`Solves14`): the singleton good set. -/
theorem success_parity_singleton {T : ℕ} (z : ℝ) (s : Fin T → Bool) (F : FTree T (Fin T → Bool))
    (G : GTree (Fin T → Bool))
    (hG : ∀ (m : ℕ → ℝ) (g : (Fin T → Bool) → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : (Fin T → Bool) → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l)
          ∂(blockSignal T (parityLaw T s))) * F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T (parityLaw T s))) :
    success G stepSig (blockSignal T (parityLaw T s)) {s} =
      F.succProb (vz z) (parityLaw T s) (fun a => decide (a = s)) := by
  refine succProb_eq_success_of_swap z (parityLaw T s) F G hG hswap {s}
    (fun a => decide (a = s)) ?_
  intro a
  simp

/-- Hypothesis Testing (`Solves19`), the `p` branch: good set `{false}`. -/
theorem success_ht_false {T : ℕ} (z : ℝ) (p : PMF (Fin T → Bool)) (F : FTree T Bool)
    (G : GTree Bool)
    (hG : ∀ (m : ℕ → ℝ) (g : Bool → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : Bool → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l)
          ∂(blockSignal T (htLaw p))) * F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T (htLaw p))) :
    success G stepSig (blockSignal T (htLaw p)) {false} =
      F.succProb (vz z) (htLaw p) (fun a => !a) := by
  refine succProb_eq_success_of_swap z (htLaw p) F G hG hswap {false} (fun a => !a) ?_
  intro a
  cases a <;> simp

/-- Hypothesis Testing (`Solves19`), the `q` branch: good set `{true}`. -/
theorem success_ht_true {T : ℕ} (z : ℝ) (q : PMF (Fin T → Bool)) (F : FTree T Bool)
    (G : GTree Bool)
    (hG : ∀ (m : ℕ → ℝ) (g : Bool → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : Bool → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l)
          ∂(blockSignal T (htLaw q))) * F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T (htLaw q))) :
    success G stepSig (blockSignal T (htLaw q)) {true} =
      F.succProb (vz z) (htLaw q) (fun a => a) := by
  refine succProb_eq_success_of_swap z (htLaw q) F G hG hswap {true} (fun a => a) ?_
  intro a
  cases a <;> simp


/-- **Theorem 49**: the sensing-time lower bound for CV Hypothesis Testing, from `lemma_22`,
`lemma_24_meas` and `lemma_48`. -/
theorem theorem_49_solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool)) (hpq : MatchingMarginals (T - c) p q)
    (hne : p ≠ q) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) (S : ℝ) (G : GTree Bool)
    (hG : IsGaussProtocol z S (pulsedSig φ) G) (hsol : Solves19 T (pulsedSig φ) p q G) :
    (T : ℝ) * (2 / (3 * l1Dist p q) * (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ *
        Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) - 1) ≤ S := by
  classical
  obtain ⟨S', G', hG'valid, hceil, hacc⟩ :=
    lemma_22 T hT z hz φ hφ (α := Bool) S G hG
  obtain ⟨F, hFvalid, hFmeas, hFid, hFswap⟩ :=
    lemma_24_meas T hT z hz (α := Bool) S' G' hG'valid
  set n : ℕ := ⌈S' / T⌉₊ with hn
  have hFvalid' : F.Valid ((n * T : ℕ) : ℝ) n 0 :=
    FTree.Valid.mono (le_ceil_mul hT S') F n 0 hFvalid
  have hsuccess_p : success G' stepSig (blockSignal T (htLaw p)) {false} =
      success G (pulsedSig φ) (blockSignal T (htLaw p)) {false} := by
    rw [success, success]
    exact lintegral_congr fun m => hacc m (({false} : Set Bool).indicator 1)
  have hsuccess_q : success G' stepSig (blockSignal T (htLaw q)) {true} =
      success G (pulsedSig φ) (blockSignal T (htLaw q)) {true} := by
    rw [success, success]
    exact lintegral_congr fun m => hacc m (({true} : Set Bool).indicator 1)
  have hp : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw p) (fun a => !a) := by
    rw [← success_ht_false z p F G' hFid (fun g => hFswap (htLaw p) g), hsuccess_p]
    exact hsol.1
  have hq : (2 / 3 : ENNReal) ≤ F.succProb (vz z) (htLaw q) (fun a => a) := by
    rw [← success_ht_true z q F G' hFid (fun g => hFswap (htLaw q) g), hsuccess_q]
    exact hsol.2
  have h48 := lemma_48 T hT z hz c hc p q hpq hne n F hFvalid' hp hq
  have hbinom : 0 < ∑ r ∈ Finset.range c, (T.choose r : ℝ) := by
    have hmem : 0 ∈ Finset.range c := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ r ∈ Finset.range c, (0:ℝ) ≤ (T.choose r : ℝ) := by
      intro r _; positivity
    have hsingle : (T.choose 0 : ℝ) ≤ ∑ r ∈ Finset.range c, (T.choose r : ℝ) :=
      Finset.single_le_sum hnonneg hmem
    have h1 : (1:ℝ) ≤ ∑ r ∈ Finset.range c, (T.choose r : ℝ) := by simpa using hsingle
    linarith
  have hl1nn : (0:ℝ) ≤ l1Dist p q := Finset.sum_nonneg fun y _ => abs_nonneg _
  have hl1 : 0 < l1Dist p q := by
    rcases lt_or_ge 0 (l1Dist p q) with h | h
    · exact h
    · exfalso
      apply hne
      have hzero : l1Dist p q = 0 := le_antisymm h hl1nn
      apply PMF.ext
      intro x
      have hterm : |(p x).toReal - (q x).toReal| = 0 := by
        have hnn : ∀ y : Fin T → Bool, (0:ℝ) ≤ |(p y).toReal - (q y).toReal| :=
          fun y => abs_nonneg _
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn y)).mp hzero
        exact this x (Finset.mem_univ x)
      have hsub : (p x).toReal - (q x).toReal = 0 := abs_eq_zero.mp hterm
      have hpt : (p x).toReal = (q x).toReal := sub_eq_zero.mp hsub
      refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp hpt
      · exact PMF.apply_ne_top p x
      · exact PMF.apply_ne_top q x
  have hcpos : (0:ℝ) < 2 / (3 * l1Dist p q) * (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ *
      Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) := by
    have h1 : (0:ℝ) < 2 / (3 * l1Dist p q) := by positivity
    have h2 : (0:ℝ) < (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ := by positivity
    have h3 : (0:ℝ) < Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) :=
      Real.exp_pos _
    exact mul_pos (mul_pos h1 h2) h3
  have hnpos : (n : ℝ) > 0 := lt_of_lt_of_le hcpos h48
  have hnne : n ≠ 0 := by
    intro h0; rw [h0] at hnpos; simp at hnpos
  have hS : (T : ℝ) * ((n : ℝ) - 1) ≤ S := ceil_arith hT hceil hnne
  have hTnn : (0:ℝ) ≤ T := by positivity
  nlinarith [h48, hS, hTnn]

end SqueezeSense

open SqueezeSense in
/-- **Theorem 49** as a top-level `solution`. -/
theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ)
    (hc : 1 ≤ c ∧ c ≤ T) (p q : PMF (Fin T → Bool)) (hpq : MatchingMarginals (T - c) p q)
    (hne : p ≠ q) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) (S : ℝ) (G : GTree Bool)
    (hG : IsGaussProtocol z S (pulsedSig φ) G) (hsol : Solves19 T (pulsedSig φ) p q G) :
    (T : ℝ) * (2 / (3 * l1Dist p q) * (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ *
        Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) - 1) ≤ S :=
  theorem_49_solution T hT z hz c hc p q hpq hne φ hφ S G hG hsol
