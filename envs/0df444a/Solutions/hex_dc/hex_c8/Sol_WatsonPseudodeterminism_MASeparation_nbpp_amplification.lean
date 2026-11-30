-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.nbpp_amplification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:25:42.057655+00:00
-- url     : https://prove2.me/submissions/e5dd2eab-eae0-470c-bc4b-5fd3076462b7

import Definitions.hex_69.hex_e6.Def_WatsonPseudodeterminism_MASeparation_Majority
import Definitions.hex_36.hex_70.Def_WatsonPseudodeterminism_MASeparation_Models

open scoped ENNReal

namespace WatsonPseudodeterminism.MASeparation
namespace MAJ

variable {X Y : Type}

theorem bind_eval (P : Protocol X Y) (next : Bool → Protocol X Y) (x : X) (y : Y) :
    (P.bind next).eval x y = (next (P.eval x y)).eval x y := by
  induction P with
  | leaf b => rfl
  | alice bit p q ihp ihq =>
    simp only [Protocol.bind, Protocol.eval]
    split_ifs <;> assumption
  | bob bit p q ihp ihq =>
    simp only [Protocol.bind, Protocol.eval]
    split_ifs <;> assumption

theorem bind_depth (P : Protocol X Y) (next : Bool → Protocol X Y) (M : ℕ)
    (hM : ∀ b, (next b).depth ≤ M) : (P.bind next).depth ≤ P.depth + M := by
  induction P with
  | leaf b => simpa [Protocol.bind, Protocol.depth] using hM b
  | alice bit p q ihp ihq =>
    simp only [Protocol.bind, Protocol.depth]
    have h1 := le_max_left p.depth q.depth
    have h2 := le_max_right p.depth q.depth
    have : max (p.bind next).depth (q.bind next).depth ≤ max p.depth q.depth + M :=
      max_le (by omega) (by omega)
    omega
  | bob bit p q ihp ihq =>
    simp only [Protocol.bind, Protocol.depth]
    have h1 := le_max_left p.depth q.depth
    have h2 := le_max_right p.depth q.depth
    have : max (p.bind next).depth (q.bind next).depth ≤ max p.depth q.depth + M :=
      max_le (by omega) (by omega)
    omega

/-- number of accepting runs -/
def cnt (x : X) (y : Y) (ps : List (Protocol X Y)) : ℕ :=
  (ps.filter (fun P => P.eval x y)).length

theorem cnt_cons (x : X) (y : Y) (P : Protocol X Y) (ps : List (Protocol X Y)) :
    cnt x y (P :: ps) = (if P.eval x y then 1 else 0) + cnt x y ps := by
  unfold cnt
  cases h : P.eval x y <;> simp [h] <;> omega

theorem maj_eval (ps : List (Protocol X Y)) (ans : List Bool) (x : X) (y : Y) :
    (majorityProtocol ps ans).eval x y =
      decide (ans.length + ps.length < 2 * ((ans.filter (fun b => b)).length + cnt x y ps)) := by
  induction ps generalizing ans with
  | nil => simp [majorityProtocol, Protocol.eval, cnt]
  | cons P rest ih =>
    simp only [majorityProtocol]
    rw [bind_eval, ih, cnt_cons]
    cases h : P.eval x y <;> simp [List.filter_cons] <;> omega

theorem maj_depth (ps : List (Protocol X Y)) (ans : List Bool) (d : ℕ)
    (h : ∀ P ∈ ps, P.depth ≤ d) : (majorityProtocol ps ans).depth ≤ ps.length * d := by
  induction ps generalizing ans with
  | nil => simp [majorityProtocol, Protocol.depth]
  | cons P rest ih =>
    simp only [majorityProtocol]
    have hP := h P (by simp)
    have := bind_depth P (fun b => majorityProtocol rest (b :: ans)) (rest.length * d)
      (fun b => ih (b :: ans) (fun Q hQ => h Q (by simp [hQ])))
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem runs_support (D : RandomProtocol X Y) (r : ℕ) (ps : List (Protocol X Y))
    (h : ps ∈ (independentRuns D r).support) : ps.length = r ∧ ∀ P ∈ ps, P ∈ D.support := by
  induction r generalizing ps with
  | zero =>
    simp only [independentRuns, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; simp
  | succ r ih =>
    simp only [independentRuns] at h
    rw [PMF.mem_support_bind_iff] at h
    obtain ⟨P, hP, hps⟩ := h
    rw [PMF.support_map] at hps
    obtain ⟨l, hl, rfl⟩ := hps
    obtain ⟨h1, h2⟩ := ih l hl
    refine ⟨by simp [h1], ?_⟩
    intro Q hQ
    simp only [List.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact hP
    · exact h2 Q hQ

theorem majority_depthBound (D : RandomProtocol X Y) (r d : ℕ) (hD : DepthBound D d) :
    DepthBound (majorityLaw D r) (2 * r * d) := by
  intro P hP
  unfold majorityLaw at hP
  rw [PMF.support_map] at hP
  obtain ⟨ps, hps, rfl⟩ := hP
  obtain ⟨hlen, hmem⟩ := runs_support D (2 * r) ps hps
  have := maj_depth ps [] d (fun Q hQ => hD Q (hmem Q hQ))
  rw [hlen] at this
  exact this

/-- expectation -/
noncomputable def E {α : Type} (q : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, q a * f a

theorem E_bind {α β : Type} (q : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    E (q.bind g) f = ∑' a, q a * E (g a) f := by
  unfold E
  simp only [PMF.bind_apply]
  calc ∑' b, (∑' a, q a * g a b) * f b = ∑' b, ∑' a, q a * (g a b * f b) := by
        congr 1; funext b; rw [← ENNReal.tsum_mul_right]; congr 1; funext a; ring
    _ = ∑' a, ∑' b, q a * (g a b * f b) := ENNReal.tsum_comm
    _ = _ := by congr 1; funext a; rw [ENNReal.tsum_mul_left]

theorem E_map {α β : Type} (q : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    E (q.map g) f = E q (fun a => f (g a)) := by
  classical
  unfold E
  simp only [PMF.map_apply]
  calc ∑' b, (∑' a, if b = g a then q a else 0) * f b
      = ∑' b, ∑' a, (if b = g a then q a * f (g a) else 0) := by
        congr 1; funext b; rw [← ENNReal.tsum_mul_right]; congr 1; funext a
        split_ifs with h
        · rw [h]
        · simp
    _ = ∑' a, ∑' b, (if b = g a then q a * f (g a) else 0) := ENNReal.tsum_comm
    _ = _ := by congr 1; funext a; rw [tsum_ite_eq]

theorem E_pure {α : Type} (a : α) (f : α → ℝ≥0∞) : E (PMF.pure a) f = f a := by
  classical
  unfold E
  simp only [PMF.pure_apply]
  calc ∑' b, (if b = a then (1 : ℝ≥0∞) else 0) * f b = ∑' b, (if b = a then f a else 0) := by
        congr 1; funext b; split_ifs with h
        · rw [h, one_mul]
        · simp
    _ = f a := tsum_ite_eq _ _

/-- one-run moment -/
noncomputable def mom (D : RandomProtocol X Y) (x : X) (y : Y) (μ : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' P, D P * μ ^ (if P.eval x y then 1 else 0)

theorem E_runs (D : RandomProtocol X Y) (x : X) (y : Y) (μ : ℝ≥0∞) (r : ℕ) :
    E (independentRuns D r) (fun ps => μ ^ (cnt x y ps)) = (mom D x y μ) ^ r := by
  induction r with
  | zero => simp [independentRuns, E_pure, cnt]
  | succ r ih =>
    simp only [independentRuns]
    rw [E_bind]
    have : ∀ P, E ((independentRuns D r).map (fun ps => P :: ps)) (fun ps => μ ^ (cnt x y ps)) =
        μ ^ (if P.eval x y then 1 else 0) * (mom D x y μ) ^ r := by
      intro P
      rw [E_map, ← ih]
      unfold E
      rw [← ENNReal.tsum_mul_left]
      congr 1; funext ps
      dsimp only
      rw [cnt_cons, pow_add]; ring
    simp only [this]
    calc ∑' P, D P * (μ ^ (if P.eval x y then 1 else 0) * (mom D x y μ) ^ r)
        = (∑' P, D P * μ ^ (if P.eval x y then 1 else 0)) * (mom D x y μ) ^ r := by
          rw [← ENNReal.tsum_mul_right]; congr 1; funext P; ring
      _ = (mom D x y μ) ^ (r + 1) := by rw [pow_succ, mul_comm]; rfl

theorem om_add {α : Type} (q : PMF α) (f : α → Bool) :
    q.toOuterMeasure {a | f a = true} + q.toOuterMeasure {a | f a = false} = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← q.tsum_coe]
  congr 1; funext a
  cases h : f a <;> simp [Set.indicator, h]

theorem om_le_one {α : Type} (q : PMF α) (f : α → Bool) :
    q.toOuterMeasure {a | f a = true} ≤ 1 := by
  rw [← om_add q f]; exact le_self_add

theorem om_le_one' {α : Type} (q : PMF α) (f : α → Bool) :
    q.toOuterMeasure {a | f a = false} ≤ 1 := by
  rw [← om_add q f]; exact le_add_self

theorem mom_eq (D : RandomProtocol X Y) (x : X) (y : Y) (μ : ℝ≥0∞) :
    mom D x y μ = μ * D.toOuterMeasure {P | P.eval x y = true} +
      D.toOuterMeasure {P | P.eval x y = false} := by
  unfold mom
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  congr 1; funext P
  cases h : P.eval x y <;> simp [Set.indicator, h, mul_comm]

/-- Markov, rejection side. -/
theorem rej_bound (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ) (μ : ℝ≥0∞) (hμ : μ ≤ 1) :
    (independentRuns D (2 * r)).toOuterMeasure
        {ps | (majorityProtocol ps).eval x y = false} * μ ^ r ≤ (mom D x y μ) ^ (2 * r) := by
  rw [← E_runs, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  unfold E
  apply ENNReal.tsum_le_tsum
  intro ps
  by_cases hS : ps ∈ {ps : List (Protocol X Y) | (majorityProtocol ps).eval x y = false}
  · rw [Set.indicator_of_mem hS]
    by_cases hq : (independentRuns D (2 * r)) ps = 0
    · simp [hq]
    · have hsupp : ps ∈ (independentRuns D (2 * r)).support := hq
      have hlen := (runs_support D (2 * r) ps hsupp).1
      have h := hS
      simp only [Set.mem_setOf_eq, maj_eval] at h
      simp only [List.length_nil, List.filter_nil, zero_add, decide_eq_false_iff_not, not_lt] at h
      rw [hlen] at h
      gcongr
      exact pow_le_pow_of_le_one (by simp) hμ (by omega)
  · rw [Set.indicator_of_notMem hS]; simp

/-- Markov, acceptance side. -/
theorem acc_bound (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ) (l : ℝ≥0∞) (hl : 1 ≤ l) :
    (independentRuns D (2 * r)).toOuterMeasure
        {ps | (majorityProtocol ps).eval x y = true} * l ^ (r + 1) ≤ (mom D x y l) ^ (2 * r) := by
  rw [← E_runs, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  unfold E
  apply ENNReal.tsum_le_tsum
  intro ps
  by_cases hS : ps ∈ {ps : List (Protocol X Y) | (majorityProtocol ps).eval x y = true}
  · rw [Set.indicator_of_mem hS]
    by_cases hq : (independentRuns D (2 * r)) ps = 0
    · simp [hq]
    · have hsupp : ps ∈ (independentRuns D (2 * r)).support := hq
      have hlen := (runs_support D (2 * r) ps hsupp).1
      have h := hS
      simp only [Set.mem_setOf_eq, maj_eval] at h
      simp only [List.length_nil, List.filter_nil, zero_add, decide_eq_true_eq] at h
      rw [hlen] at h
      gcongr
      exact pow_le_pow_right₀ hl (by omega)
  · rw [Set.indicator_of_notMem hS]; simp

theorem acceptance_nonneg (D : RandomProtocol X Y) (x : X) (y : Y) : 0 ≤ acceptance D x y :=
  ENNReal.toReal_nonneg

theorem acceptance_le_one (D : RandomProtocol X Y) (x : X) (y : Y) : acceptance D x y ≤ 1 := by
  unfold acceptance
  have := om_le_one D (fun P => P.eval x y)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

theorem rej_real (D : RandomProtocol X Y) (x : X) (y : Y) :
    (D.toOuterMeasure {P | P.eval x y = false}).toReal = 1 - acceptance D x y := by
  unfold acceptance
  have h := om_add D (fun P => P.eval x y)
  have h1 := om_le_one D (fun P => P.eval x y)
  have h2 := om_le_one' D (fun P => P.eval x y)
  have : (D.toOuterMeasure {P | P.eval x y = true}).toReal +
      (D.toOuterMeasure {P | P.eval x y = false}).toReal = 1 := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
      (ne_top_of_le_ne_top ENNReal.one_ne_top h2)]
    rw [h]; simp
  linarith

theorem mom_real (D : RandomProtocol X Y) (x : X) (y : Y) (μ : ℝ) (hμ : 0 ≤ μ) :
    (mom D x y (ENNReal.ofReal μ)).toReal = μ * acceptance D x y + (1 - acceptance D x y) := by
  rw [mom_eq, ← rej_real]
  have h1 := om_le_one D (fun P => P.eval x y)
  have h2 := om_le_one' D (fun P => P.eval x y)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top h1)) (ne_top_of_le_ne_top ENNReal.one_ne_top h2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ]
  rfl

theorem maj_acc_eq (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ) :
    acceptance (majorityLaw D r) x y =
      ((independentRuns D (2 * r)).toOuterMeasure
        {ps | (majorityProtocol ps).eval x y = true}).toReal := by
  unfold acceptance majorityLaw
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem maj_rej_eq (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ) :
    1 - acceptance (majorityLaw D r) x y =
      ((independentRuns D (2 * r)).toOuterMeasure
        {ps | (majorityProtocol ps).eval x y = false}).toReal := by
  rw [← rej_real]
  unfold majorityLaw
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem maj_rej_real (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ) (μ : ℝ) (h0 : 0 ≤ μ)
    (h1 : μ ≤ 1) :
    (1 - acceptance (majorityLaw D r) x y) * μ ^ r ≤
      (μ * acceptance D x y + (1 - acceptance D x y)) ^ (2 * r) := by
  have hb := rej_bound D x y r (ENNReal.ofReal μ) (ENNReal.ofReal_le_one.2 h1)
  have hfin : mom D x y (ENNReal.ofReal μ) ^ (2 * r) ≠ ⊤ := by
    apply ENNReal.pow_ne_top
    rw [mom_eq]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (om_le_one D _)),
      ne_top_of_le_ne_top ENNReal.one_ne_top (om_le_one' D _)⟩
  have := ENNReal.toReal_mono hfin hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h0, ENNReal.toReal_pow,
    mom_real D x y μ h0, ← maj_rej_eq] at this
  exact this

theorem maj_acc_real (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ) (l : ℝ) (h1 : 1 ≤ l) :
    acceptance (majorityLaw D r) x y * l ^ (r + 1) ≤
      (l * acceptance D x y + (1 - acceptance D x y)) ^ (2 * r) := by
  have h0 : (0 : ℝ) ≤ l := by linarith
  have hb := acc_bound D x y r (ENNReal.ofReal l) (by simpa using ENNReal.ofReal_le_ofReal h1)
  have hfin : mom D x y (ENNReal.ofReal l) ^ (2 * r) ≠ ⊤ := by
    apply ENNReal.pow_ne_top
    rw [mom_eq]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (om_le_one D _)),
      ne_top_of_le_ne_top ENNReal.one_ne_top (om_le_one' D _)⟩
  have := ENNReal.toReal_mono hfin hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h0, ENNReal.toReal_pow,
    mom_real D x y l h0, ← maj_acc_eq] at this
  exact this

end MAJ
end WatsonPseudodeterminism.MASeparation

namespace WatsonPseudodeterminism.MASeparation
namespace MAJ

theorem hi2 {X Y : Type} (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ)
    (h : (2 / 3 : ℝ) ≤ acceptance D x y) :
    1 - (8 / 9 : ℝ) ^ r ≤ acceptance (majorityLaw D r) x y := by
  have hb := maj_rej_real D x y r (1 / 2) (by norm_num) (by norm_num)
  have hp1 := acceptance_le_one D x y
  set p := acceptance D x y
  set a := acceptance (majorityLaw D r) x y
  have hX0 : 0 ≤ 1 / 2 * p + (1 - p) := by linarith
  have hX1 : 1 / 2 * p + (1 - p) ≤ 2 / 3 := by linarith
  have hpow : (1 / 2 * p + (1 - p)) ^ (2 * r) ≤ (4 / 9 : ℝ) ^ r := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have h2 : (1 / 2 : ℝ) ^ r * 2 ^ r = 1 := by rw [← mul_pow]; norm_num
  have : 1 - a ≤ (8 / 9 : ℝ) ^ r := by
    calc 1 - a = (1 - a) * (1 / 2 : ℝ) ^ r * 2 ^ r := by rw [mul_assoc, h2, mul_one]
      _ ≤ (4 / 9 : ℝ) ^ r * 2 ^ r := by
          apply mul_le_mul_of_nonneg_right (le_trans hb hpow) (by positivity)
      _ = (8 / 9 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  linarith

theorem lo2 {X Y : Type} (D : RandomProtocol X Y) (x : X) (y : Y) (r : ℕ)
    (h : acceptance D x y ≤ (1 / 3 : ℝ)) :
    acceptance (majorityLaw D r) x y ≤ (8 / 9 : ℝ) ^ r := by
  have hb := maj_acc_real D x y r 2 (by norm_num)
  have hp0 := acceptance_nonneg D x y
  have ha0 := acceptance_nonneg (majorityLaw D r) x y
  set p := acceptance D x y
  set a := acceptance (majorityLaw D r) x y
  have hX0 : 0 ≤ 2 * p + (1 - p) := by linarith
  have hX1 : 2 * p + (1 - p) ≤ 4 / 3 := by linarith
  have hpow : (2 * p + (1 - p)) ^ (2 * r) ≤ (16 / 9 : ℝ) ^ r := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have hle : a * 2 ^ r ≤ (8 / 9 : ℝ) ^ r * 2 ^ r := by
    calc a * 2 ^ r ≤ a * 2 ^ (r + 1) := by
          apply mul_le_mul_of_nonneg_left _ ha0
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
      _ ≤ (16 / 9 : ℝ) ^ r := le_trans hb hpow
      _ = (8 / 9 : ℝ) ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
  exact le_of_mul_le_mul_right hle h2

end MAJ
end WatsonPseudodeterminism.MASeparation

open WatsonPseudodeterminism.MASeparation in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (X Y : Type) (F : PartialFn X Y) (d : ℕ),
      NBPPProtocol F d → NBPPProtocolErr ε F (C * d) := by
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (8 / 9 : ℝ) < 1)
  have hq : (8 / 9 : ℝ) ^ (r + 1) ≤ ε :=
    le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r)) hr.le
  refine ⟨2 * (r + 1), fun X Y F d h => ?_⟩
  obtain ⟨k, D, hk, hdep, hgap, hcomp, hsound⟩ := h
  have hd : d ≤ 2 * (r + 1) * d := Nat.le_mul_of_pos_left d (by omega)
  refine ⟨k, fun i => majorityLaw (D i) (r + 1),
    le_trans hk (Nat.pow_le_pow_right (by norm_num) hd), ?_, ?_, ?_, ?_⟩
  · intro i
    exact MAJ.majority_depthBound (D i) (r + 1) d (hdep i)
  · intro x y hv i
    have h0 := MAJ.acceptance_nonneg (majorityLaw (D i) (r + 1)) x y
    have h1 := MAJ.acceptance_le_one (majorityLaw (D i) (r + 1)) x y
    rcases hgap x y hv i with ⟨_, hlo⟩ | ⟨hhi, _⟩
    · left
      exact ⟨h0, le_trans (MAJ.lo2 (D i) x y (r + 1) hlo) hq⟩
    · right
      have := MAJ.hi2 (D i) x y (r + 1) (by linarith)
      exact ⟨by linarith, h1⟩
  · intro x y hxy
    obtain ⟨i, hi⟩ := hcomp x y hxy
    refine ⟨i, ?_⟩
    have := MAJ.hi2 (D i) x y (r + 1) (by linarith)
    show 1 - ε ≤ acceptance (majorityLaw (D i) (r + 1)) x y
    linarith
  · intro x y hxy i
    exact le_trans (MAJ.lo2 (D i) x y (r + 1) (hsound x y hxy i)) hq
