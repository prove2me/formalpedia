-- Prove2me | solution 1 for BauerleRiederMDP.AmericanPut.example_11_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:08:28.861891+00:00
-- url     : https://prove2.me/submissions/6471c4be-9e42-40d2-8e56-1e37cbe60df7

import Mathlib
import Definitions.hex_1a.hex_53.Def_BauerleRiederMDP_AmericanPut_BinomialMarket_putT
import Definitions.hex_b7.hex_38.Def_BauerleRiederMDP_AmericanPut_BinomialMarket_exerciseValue
import Definitions.hex_8e.hex_38.Def_BauerleRiederMDP_AmericanPut_BinomialMarket_policyTime
import Definitions.hex_51.hex_4b.Def_BauerleRiederMDP_AmericanPut_BinomialMarket_exerciseRegion
import Definitions.hex_9a.hex_e8.Def_BauerleRiederMDP_AmericanPut_BinomialMarket_q

open MeasureTheory Filter Topology
open scoped ENNReal
open FinancialDerivatives.FD04 (putPayoff)

namespace BauerleRiederMDP.AmericanPut.APSol

variable (M : BinomialMarket) (K : ℝ)

lemma u_pos : 0 < M.u := by linarith [M.d_pos, M.d_lt, M.lt_u, M.i_nonneg]
lemma d_lt_u : M.d < M.u := by linarith [M.d_pos, M.d_lt, M.lt_u, M.i_nonneg]
lemma beta_pos : 0 < M.beta := by unfold BinomialMarket.beta; have := M.i_nonneg; positivity
lemma beta_le_one : M.beta ≤ 1 := by
  unfold BinomialMarket.beta; exact inv_le_one_of_one_le₀ (by linarith [M.i_nonneg])
lemma q_pos : 0 < M.q := by
  unfold BinomialMarket.q; exact div_pos (by linarith [M.d_lt]) (by linarith [d_lt_u M])
lemma q_lt_one : M.q < 1 := by
  unfold BinomialMarket.q; rw [div_lt_one (by linarith [d_lt_u M])]; linarith [M.lt_u]
lemma mart : M.beta * (M.q * M.u + (1 - M.q) * M.d) = 1 := by
  unfold BinomialMarket.beta BinomialMarket.q
  have h : M.u - M.d ≠ 0 := by linarith [d_lt_u M]
  have h2 : 1 + M.i ≠ 0 := by linarith [M.i_nonneg]
  field_simp
  ring

lemma payoff_nonneg (x : ℝ) : 0 ≤ putPayoff K x := le_max_right _ _
lemma payoff_le (hK : 0 ≤ K) (x : ℝ) (hx : 0 ≤ x) : putPayoff K x ≤ K := by
  unfold putPayoff; exact max_le (by linarith) hK
lemma payoff_anti (x y : ℝ) (h : x ≤ y) : putPayoff K y ≤ putPayoff K x := by
  unfold putPayoff; exact max_le_max (by linarith) le_rfl
lemma payoff_zero : putPayoff K 0 = max K 0 := by unfold putPayoff; simp
lemma payoff_id (x y : ℝ) (h : x ≤ y) : putPayoff K x + x ≤ putPayoff K y + y := by
  unfold putPayoff
  rcases le_total (K - x) 0 with h1 | h1
  · rw [max_eq_right h1]; have : max (K - y) 0 = 0 := max_eq_right (by linarith); rw [this]; linarith
  · rw [max_eq_left h1]; have := le_max_left (K - y) 0; linarith

/-- `J n = 𝒯^n g`. -/
noncomputable def J (n : ℕ) : ℝ → ℝ := (M.putT K)^[n] (putPayoff K)

lemma J_zero : J M K 0 = putPayoff K := rfl
lemma J_succ (n : ℕ) : J M K (n + 1) = M.putT K (J M K n) := by
  unfold J; rw [Function.iterate_succ_apply']

lemma putT_ge_payoff (v : ℝ → ℝ) (x : ℝ) : putPayoff K x ≤ M.putT K v x := le_max_left _ _
lemma putT_ge_cont (v : ℝ → ℝ) (x : ℝ) :
    M.beta * (M.q * v (x * M.u) + (1 - M.q) * v (x * M.d)) ≤ M.putT K v x := le_max_right _ _

lemma xu_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * M.u := mul_nonneg hx (u_pos M).le
lemma xd_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * M.d := mul_nonneg hx M.d_pos.le

lemma cont_mono {v w : ℝ → ℝ} (h : ∀ y, 0 ≤ y → v y ≤ w y) {x : ℝ} (hx : 0 ≤ x) :
    M.beta * (M.q * v (x * M.u) + (1 - M.q) * v (x * M.d)) ≤
      M.beta * (M.q * w (x * M.u) + (1 - M.q) * w (x * M.d)) := by
  have hq := q_pos M; have hq1 := q_lt_one M; have hb := beta_pos M
  have h1 := h _ (xu_nonneg M hx); have h2 := h _ (xd_nonneg M hx)
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left h1 hq.le
  · exact mul_le_mul_of_nonneg_left h2 (by linarith)

lemma putT_mono {v w : ℝ → ℝ} (h : ∀ y, 0 ≤ y → v y ≤ w y) {x : ℝ} (hx : 0 ≤ x) :
    M.putT K v x ≤ M.putT K w x :=
  max_le_max le_rfl (cont_mono M h hx)

lemma putT_congr {v w : ℝ → ℝ} (h : ∀ y, 0 ≤ y → v y = w y) {x : ℝ} (hx : 0 ≤ x) :
    M.putT K v x = M.putT K w x :=
  le_antisymm (putT_mono M K (fun y hy => (h y hy).le) hx)
    (putT_mono M K (fun y hy => (h y hy).ge) hx)

lemma payoff_le_J (n : ℕ) (x : ℝ) : putPayoff K x ≤ J M K n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [J_succ]; exact putT_ge_payoff M K _ x

lemma J_nonneg (n : ℕ) (x : ℝ) : 0 ≤ J M K n x := (payoff_nonneg K x).trans (payoff_le_J M K n x)

lemma J_le_K (hK : 0 ≤ K) (n : ℕ) : ∀ x, 0 ≤ x → J M K n x ≤ K := by
  induction n with
  | zero => exact fun x hx => payoff_le K hK x hx
  | succ n ih =>
    intro x hx
    rw [J_succ]
    apply max_le (payoff_le K hK x hx)
    have h1 := ih _ (xu_nonneg M hx); have h2 := ih _ (xd_nonneg M hx)
    have hq := q_pos M; have hq1 := q_lt_one M; have hb := beta_pos M; have hb1 := beta_le_one M
    have : M.q * J M K n (x * M.u) + (1 - M.q) * J M K n (x * M.d) ≤ K := by
      nlinarith
    calc M.beta * (M.q * J M K n (x * M.u) + (1 - M.q) * J M K n (x * M.d)) ≤ 1 * K := by
          apply mul_le_mul hb1 this (by
            have := J_nonneg M K n (x * M.u); have := J_nonneg M K n (x * M.d); nlinarith) zero_le_one
      _ = K := one_mul K

lemma J_mono_succ (n : ℕ) : ∀ x, 0 ≤ x → J M K n x ≤ J M K (n + 1) x := by
  induction n with
  | zero => intro x _; exact payoff_le_J M K 1 x
  | succ n ih =>
    intro x hx
    have := putT_mono M K ih hx
    rwa [← J_succ M K n, ← J_succ M K (n + 1)] at this

lemma J_mono {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : 0 ≤ x) : J M K m x ≤ J M K n x := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (J_mono_succ M K _ x hx)

/-- Superharmonic majorant. -/
def IsSHM (v : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → putPayoff K x ≤ v x ∧
    M.beta * (M.q * v (x * M.u) + (1 - M.q) * v (x * M.d)) ≤ v x

lemma J_le_SHM {v : ℝ → ℝ} (hv : IsSHM M K v) (n : ℕ) : ∀ x, 0 ≤ x → J M K n x ≤ v x := by
  induction n with
  | zero => exact fun x hx => (hv x hx).1
  | succ n ih =>
    intro x hx; rw [J_succ]
    exact max_le (hv x hx).1 ((cont_mono M ih hx).trans (hv x hx).2)

/-- `J = lim J_n = sup J_n`. -/
noncomputable def Jl (x : ℝ) : ℝ := ⨆ n, J M K n x

lemma J_bdd (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) : BddAbove (Set.range fun n => J M K n x) :=
  ⟨K, by rintro _ ⟨n, rfl⟩; exact J_le_K M K hK n x hx⟩

lemma J_le_Jl (hK : 0 ≤ K) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : J M K n x ≤ Jl M K x :=
  le_ciSup (J_bdd M K hK hx) n

lemma Jl_le_K (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) : Jl M K x ≤ K :=
  ciSup_le fun n => J_le_K M K hK n x hx

lemma Jl_nonneg (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Jl M K x :=
  (J_nonneg M K 0 x).trans (J_le_Jl M K hK 0 hx)

lemma payoff_le_Jl (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) : putPayoff K x ≤ Jl M K x :=
  (payoff_le_J M K 0 x).trans (J_le_Jl M K hK 0 hx)

lemma J_tendsto (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => J M K n x) atTop (𝓝 (Jl M K x)) :=
  tendsto_atTop_ciSup (fun _ _ h => J_mono M K h hx) (J_bdd M K hK hx)

lemma Jl_le_SHM (hK : 0 ≤ K) {v : ℝ → ℝ} (hv : IsSHM M K v) {x : ℝ} (hx : 0 ≤ x) :
    Jl M K x ≤ v x :=
  ciSup_le fun n => J_le_SHM M K hv n x hx

lemma Jl_fixed (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) : M.putT K (Jl M K) x = Jl M K x := by
  have h1 : Tendsto (fun n => J M K (n + 1) x) atTop (𝓝 (Jl M K x)) :=
    (J_tendsto M K hK hx).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => J M K (n + 1) x) atTop (𝓝 (M.putT K (Jl M K) x)) := by
    simp only [J_succ]
    unfold BinomialMarket.putT
    have hu := J_tendsto M K hK (xu_nonneg M hx)
    have hd := J_tendsto M K hK (xd_nonneg M hx)
    exact tendsto_const_nhds.max (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul hd)))
  exact tendsto_nhds_unique h2 h1

lemma Jl_SHM (hK : 0 ≤ K) : IsSHM M K (Jl M K) := fun x hx =>
  ⟨(putT_ge_payoff M K _ x).trans (Jl_fixed M K hK hx).le,
   (putT_ge_cont M K _ x).trans (Jl_fixed M K hK hx).le⟩

/-! Monotonicity in `x`. -/

lemma J_anti (n : ℕ) : ∀ x y, 0 ≤ x → x ≤ y → J M K n y ≤ J M K n x := by
  induction n with
  | zero => intro x y _ h; exact payoff_anti K x y h
  | succ n ih =>
    intro x y hx h
    rw [J_succ]
    apply max_le_max (payoff_anti K x y h)
    have hq := q_pos M; have hq1 := q_lt_one M; have hb := beta_pos M
    have h1 := ih (x * M.u) (y * M.u) (xu_nonneg M hx)
      (mul_le_mul_of_nonneg_right h (u_pos M).le)
    have h2 := ih (x * M.d) (y * M.d) (xd_nonneg M hx)
      (mul_le_mul_of_nonneg_right h M.d_pos.le)
    apply mul_le_mul_of_nonneg_left _ hb.le
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hq.le)
      (mul_le_mul_of_nonneg_left h2 (by linarith))

lemma J_add_id (n : ℕ) : ∀ x y, 0 ≤ x → x ≤ y → J M K n x + x ≤ J M K n y + y := by
  induction n with
  | zero => intro x y _ h; exact payoff_id K x y h
  | succ n ih =>
    intro x y hx h
    rw [J_succ]
    unfold BinomialMarket.putT
    have hq := q_pos M; have hq1 := q_lt_one M; have hb := beta_pos M
    have hm := mart M
    have h1 := ih (x * M.u) (y * M.u) (xu_nonneg M hx)
      (mul_le_mul_of_nonneg_right h (u_pos M).le)
    have h2 := ih (x * M.d) (y * M.d) (xd_nonneg M hx)
      (mul_le_mul_of_nonneg_right h M.d_pos.le)
    have key : ∀ z : ℝ, M.beta * (M.q * J M K n (z * M.u) + (1 - M.q) * J M K n (z * M.d)) + z =
        M.beta * (M.q * (J M K n (z * M.u) + z * M.u) + (1 - M.q) * (J M K n (z * M.d) + z * M.d)) := by
      intro z
      have : z = M.beta * (M.q * M.u + (1 - M.q) * M.d) * z := by rw [hm, one_mul]
      linear_combination this
    rw [← max_add_add_right, ← max_add_add_right, key, key]
    apply max_le_max (payoff_id K x y h)
    apply mul_le_mul_of_nonneg_left _ hb.le
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hq.le)
      (mul_le_mul_of_nonneg_left h2 (by linarith))

lemma Jl_anti (hK : 0 ≤ K) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : Jl M K y ≤ Jl M K x :=
  ciSup_le fun n => (J_anti M K n x y hx h).trans (J_le_Jl M K hK n hx)

lemma Jl_add_id (hK : 0 ≤ K) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    Jl M K x + x ≤ Jl M K y + y := by
  have hy : 0 ≤ y := hx.trans h
  have : Jl M K x ≤ Jl M K y + y - x :=
    ciSup_le fun n => by
      have := J_add_id M K n x y hx h; have := J_le_Jl M K hK n hy; linarith
  linarith

lemma J_lower (n : ℕ) : ∀ x, 0 ≤ x →
    (M.beta * (1 - M.q)) ^ n * putPayoff K (x * M.d ^ n) ≤ J M K n x := by
  induction n with
  | zero => intro x _; simp [J_zero]
  | succ n ih =>
    intro x hx
    rw [J_succ]
    refine le_trans ?_ (putT_ge_cont M K _ x)
    have hq := q_pos M; have hq1 := q_lt_one M; have hb := beta_pos M
    have h2 := ih (x * M.d) (xd_nonneg M hx)
    have h3 := J_nonneg M K n (x * M.u)
    rw [pow_succ', mul_assoc, show x * M.d ^ (n + 1) = x * M.d * M.d ^ n by ring]
    have hb1 : 0 ≤ M.beta * (1 - M.q) := mul_nonneg hb.le (by linarith)
    calc M.beta * (1 - M.q) * ((M.beta * (1 - M.q)) ^ n * putPayoff K (x * M.d * M.d ^ n))
        ≤ M.beta * (1 - M.q) * J M K n (x * M.d) := mul_le_mul_of_nonneg_left h2 hb1
      _ ≤ M.beta * (M.q * J M K n (x * M.u) + (1 - M.q) * J M K n (x * M.d)) := by
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hb.le
          have := mul_nonneg hq.le h3; linarith

lemma Jl_pos (hK : 0 < K) (hd : M.d < 1) {x : ℝ} (hx : 0 ≤ x) : 0 < Jl M K x := by
  have ht : Tendsto (fun n => x * M.d ^ n) atTop (𝓝 (x * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one M.d_pos.le hd)
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hK)).exists
  have hq := q_pos M; have hq1 := q_lt_one M; have hb := beta_pos M
  have hp : 0 < putPayoff K (x * M.d ^ n) := by
    unfold putPayoff; exact lt_max_of_lt_left (by linarith)
  have := J_lower M K n x hx
  have h0 : 0 < (M.beta * (1 - M.q)) ^ n := pow_pos (mul_pos hb (by linarith)) n
  exact lt_of_lt_of_le (mul_pos h0 hp) (this.trans (J_le_Jl M K hK.le n hx))

end BauerleRiederMDP.AmericanPut.APSol


open MeasureTheory Filter Topology
open scoped ENNReal
open FinancialDerivatives.FD04 (putPayoff)

namespace BauerleRiederMDP.AmericanPut.APSol

variable (M : BinomialMarket) (K : ℝ)

/-! ### Path space -/

def consB (b : Bool) (ω : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => ω n

def tailB (ω : ℕ → Bool) : ℕ → Bool := fun n => ω (n + 1)

@[simp] lemma consB_zero (b : Bool) (ω : ℕ → Bool) : consB b ω 0 = b := rfl
@[simp] lemma consB_succ (b : Bool) (ω : ℕ → Bool) (n : ℕ) : consB b ω (n + 1) = ω n := rfl
@[simp] lemma tailB_consB (b : Bool) (ω : ℕ → Bool) : tailB (consB b ω) = ω := rfl

lemma measurable_consB (b : Bool) : Measurable (consB b) := by
  refine measurable_pi_lambda _ (fun n => ?_)
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

noncomputable def coin : Measure Bool :=
  ENNReal.ofReal M.q • Measure.dirac true + ENNReal.ofReal (1 - M.q) • Measure.dirac false

lemma ofReal_q_add : ENNReal.ofReal M.q + ENNReal.ofReal (1 - M.q) = 1 := by
  rw [← ENNReal.ofReal_add (q_pos M).le (by linarith [q_lt_one M])]; simp

instance coin_prob : IsProbabilityMeasure (coin M) := by
  constructor
  simp [coin, ofReal_q_add]

lemma pathLaw_eq : M.pathLaw = Measure.infinitePi (fun _ : ℕ => coin M) := rfl

instance pathLaw_prob : IsProbabilityMeasure M.pathLaw := by
  rw [pathLaw_eq]; infer_instance

open Classical in
lemma preimage_consB_pi (b : Bool) (n : ℕ) (t : ℕ → Set Bool) :
    consB b ⁻¹' Set.pi (↑(Finset.range (n + 1))) t =
      if b ∈ t 0 then Set.pi (↑(Finset.range n)) (fun k => t (k + 1)) else ∅ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  split_ifs with hb
  · simp only [Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h k hk; exact h (k + 1) (by omega)
    · intro h k hk
      cases k with
      | zero => exact hb
      | succ k => exact h k (by omega)
  · simp only [Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, by omega, hb⟩

open Classical in
lemma pathLaw_split : M.pathLaw =
    ENNReal.ofReal M.q • M.pathLaw.map (consB true) +
      ENNReal.ofReal (1 - M.q) • M.pathLaw.map (consB false) := by
  symm
  rw [pathLaw_eq]
  apply Measure.eq_infinitePi
  -- reduce to ranges
  have key : ∀ (n : ℕ) (t : ℕ → Set Bool), (∀ i, MeasurableSet (t i)) →
      (ENNReal.ofReal M.q • (Measure.infinitePi fun _ : ℕ => coin M).map (consB true) +
        ENNReal.ofReal (1 - M.q) • (Measure.infinitePi fun _ : ℕ => coin M).map (consB false))
        (Set.pi (↑(Finset.range n)) t) = ∏ i ∈ Finset.range n, coin M (t i) := by
    intro n t ht
    have hpi : ∀ m (s : ℕ → Set Bool), (∀ i, MeasurableSet (s i)) →
        MeasurableSet (Set.pi (↑(Finset.range m)) s) :=
      fun m s hs => MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => hs i)
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply (measurable_consB true) (hpi n t ht),
      Measure.map_apply (measurable_consB false) (hpi n t ht)]
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.coe_empty, Set.empty_pi, Set.preimage_univ,
        measure_univ, smul_eq_mul, mul_one, Finset.prod_empty]
      exact ofReal_q_add M
    | succ n =>
      have hc : coin M (t 0) = ENNReal.ofReal M.q * (if true ∈ t 0 then 1 else 0) +
          ENNReal.ofReal (1 - M.q) * (if false ∈ t 0 then 1 else 0) := by
        simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (ht 0), Set.indicator_apply, Pi.one_apply]
      have hP := Measure.infinitePi_pi (fun _ => coin M) (s := Finset.range n)
        (t := fun k => t (k + 1)) (fun i _ => ht (i + 1))
      rw [preimage_consB_pi, preimage_consB_pi, Finset.prod_range_succ', hc]
      split_ifs <;> simp only [hP, measure_empty, smul_eq_mul] <;> ring
  intro s t ht
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N :=
    ⟨s.sup id + 1, fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  classical
  let t' : ℕ → Set Bool := fun i => if i ∈ s then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := fun i => by
    simp only [t']; split_ifs; exacts [ht i, MeasurableSet.univ]
  have hset : Set.pi (↑s) t = Set.pi (↑(Finset.range N)) t' := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, t']
    constructor
    · intro h i _; split_ifs with hi; exacts [h i hi, Set.mem_univ _]
    · intro h i hi; have := h i (hN hi); rwa [if_pos hi] at this
  have hprod : ∏ i ∈ s, coin M (t i) = ∏ i ∈ Finset.range N, coin M (t' i) := by
    rw [← Finset.prod_subset hN (fun i _ hi => by simp only [t', if_neg hi, measure_univ])]
    exact Finset.prod_congr rfl (fun i hi => by simp [t', hi])
  rw [hset, hprod]
  exact key N t' ht'

lemma lintegral_split {F : (ℕ → Bool) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂M.pathLaw = ENNReal.ofReal M.q * ∫⁻ ω, F (consB true ω) ∂M.pathLaw +
      ENNReal.ofReal (1 - M.q) * ∫⁻ ω, F (consB false ω) ∂M.pathLaw := by
  conv_lhs => rw [pathLaw_split]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hF (measurable_consB true), lintegral_map hF (measurable_consB false)]
  rfl

lemma enat_add_one_sub_one (a : ℕ∞) : a + 1 - 1 = a := by
  cases a with
  | top => rfl
  | coe n => norm_cast

lemma enat_top_ne (n : ℕ) : (⊤ : ℕ∞) ≠ (n : ℕ∞) + 1 := by
  intro h; exact ENat.top_ne_natCast (n + 1) (by exact_mod_cast h)

/-! ### Stock -/

lemma stock_zero (x : ℝ) (ω : ℕ → Bool) : M.stock x 0 ω = x := by
  simp [BinomialMarket.stock]

lemma stock_consB (x : ℝ) (b : Bool) (n : ℕ) (ω : ℕ → Bool) :
    M.stock x (n + 1) (consB b ω) = M.stock (x * (if b then M.u else M.d)) n ω := by
  unfold BinomialMarket.stock
  rw [Finset.prod_range_succ']
  simp only [consB_succ, consB_zero]
  rw [← mul_assoc]; exact mul_right_comm x _ _

lemma stock_congr (x : ℝ) (n : ℕ) {ω ω' : ℕ → Bool} (h : ∀ k < n, ω k = ω' k) :
    M.stock x n ω = M.stock x n ω' := by
  unfold BinomialMarket.stock
  congr 1
  exact Finset.prod_congr rfl (fun k hk => by rw [h k (Finset.mem_range.1 hk)])

lemma measurable_stock (x : ℝ) (n : ℕ) : Measurable (M.stock x n) := by
  unfold BinomialMarket.stock
  refine Measurable.const_mul ?_ x
  refine Finset.measurable_prod _ (fun k _ => ?_)
  exact (measurable_from_top (f := fun b : Bool => if b then M.u else M.d)).comp
    (measurable_pi_apply k)

lemma ub_of_bool (b : Bool) : (if b then M.u else M.d) = if b then M.u else M.d := rfl

/-! ### Rewards -/

noncomputable def payF (x : ℝ) (t : ℕ∞) (ω : ℕ → Bool) : ℝ≥0∞ :=
  match t with
    | ⊤ => 0
    | (n : ℕ) => ENNReal.ofReal (M.beta ^ n * putPayoff K (M.stock x n ω))

lemma payF_top (x : ℝ) (ω : ℕ → Bool) : payF M K x ⊤ ω = 0 := rfl
lemma payF_coe (x : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    payF M K x (n : ℕ∞) ω = ENNReal.ofReal (M.beta ^ n * putPayoff K (M.stock x n ω)) := rfl

lemma putReward_eq (x : ℝ) (τ : (ℕ → Bool) → ℕ∞) :
    M.putReward K x τ = ∫⁻ ω, payF M K x (τ ω) ω ∂M.pathLaw := rfl

lemma measurable_payF (x : ℝ) {τ : (ℕ → Bool) → ℕ∞} (hτ : Measurable τ) :
    Measurable (fun ω => payF M K x (τ ω) ω) := by
  have h : Measurable (fun p : ℕ∞ × (ℕ → Bool) => payF M K x p.1 p.2) := by
    apply measurable_from_prod_countable_right
    intro t
    cases t with
    | top => exact measurable_const
    | coe n =>
      simp only [payF]
      refine ENNReal.measurable_ofReal.comp (Measurable.const_mul ?_ _)
      unfold putPayoff
      exact ((measurable_const.sub (measurable_stock M x n)).max measurable_const)
  exact h.comp (hτ.prodMk measurable_id)

lemma payF_consB (x : ℝ) (b : Bool) (t : ℕ∞) (ht : t ≠ 0) (ω : ℕ → Bool) :
    payF M K x t (consB b ω) =
      ENNReal.ofReal M.beta * payF M K (x * (if b then M.u else M.d)) (t - 1) ω := by
  cases t with
  | top => simp [payF_top]
  | coe m =>
    cases m with
    | zero => exact absurd rfl ht
    | succ k =>
      have : ((k + 1 : ℕ) : ℕ∞) - 1 = (k : ℕ∞) := by
        rw [Nat.cast_add, Nat.cast_one]; exact enat_add_one_sub_one _
      rw [this, payF_coe, payF_coe, stock_consB, ← ENNReal.ofReal_mul (beta_pos M).le]
      congr 1; ring

lemma payF_zero (x : ℝ) (ω : ℕ → Bool) : payF M K x 0 ω = ENNReal.ofReal (putPayoff K x) := by
  rw [← Nat.cast_zero, payF_coe, stock_zero]; simp

/-! ### Stopping times -/

lemma st_measurableSet {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingTime τ) (n : ℕ) :
    MeasurableSet {ω | τ ω = (n : ℕ∞)} := by
  let r : (ℕ → Bool) → (Fin n → Bool) := fun ω i => ω i
  have hr : Measurable r := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have : {ω | τ ω = (n : ℕ∞)} = r ⁻¹' (r '' {ω | τ ω = (n : ℕ∞)}) := by
    ext ω
    constructor
    · intro h; exact ⟨ω, h, rfl⟩
    · rintro ⟨ω₀, h₀, he⟩
      refine hτ n ω₀ ω (fun k hk => ?_) h₀
      have := congrFun he ⟨k, hk⟩
      exact this
  rw [this]
  exact hr (Set.toFinite _).measurableSet

lemma st_measurable {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingTime τ) : Measurable τ := by
  apply measurable_to_countable'
  intro y
  cases y with
  | coe n => exact st_measurableSet hτ n
  | top =>
    have : τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω = (n : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      constructor
      · intro h n; rw [h]; exact ENat.top_ne_natCast n
      · intro h; cases hω : τ ω with
        | top => rfl
        | coe n => exact absurd hω (h n)
    rw [this]
    exact (MeasurableSet.iUnion fun n => st_measurableSet hτ n).compl

lemma st_dich {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingTime τ) :
    (∀ ω, τ ω = 0) ∨ (∀ ω, τ ω ≠ 0) := by
  by_cases h : ∃ ω, τ ω = 0
  · left
    obtain ⟨ω, hω⟩ := h
    intro ω'
    have := hτ 0 ω ω' (fun k hk => absurd hk (Nat.not_lt_zero k)) (by simpa using hω)
    simpa using this
  · right; push Not at h; exact h

lemma st_const (c : ℕ∞) : IsStoppingTime (fun _ : ℕ → Bool => c) :=
  fun _ _ _ _ h => h

lemma enat_sub_one_eq {t : ℕ∞} (ht : t ≠ 0) (n : ℕ) : t - 1 = (n : ℕ∞) ↔ t = ((n + 1 : ℕ) : ℕ∞) := by
  cases t with
  | top =>
    simp only [ENat.top_sub_one]
    exact ⟨fun h => absurd h (ENat.top_ne_natCast n), fun h => absurd h (ENat.top_ne_natCast (n + 1))⟩
  | coe m =>
    cases m with
    | zero => exact absurd rfl ht
    | succ k =>
      have : ((k + 1 : ℕ) : ℕ∞) - 1 = (k : ℕ∞) := by
        rw [Nat.cast_add, Nat.cast_one]; exact enat_add_one_sub_one _
      rw [this]; simp

lemma st_shift {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingTime τ) (h0 : ∀ ω, τ ω ≠ 0) (b : Bool) :
    IsStoppingTime (fun ω => τ (consB b ω) - 1) := by
  intro n ω ω' hagree h
  simp only at h ⊢
  rw [enat_sub_one_eq (h0 _)] at h ⊢
  refine hτ (n + 1) _ _ (fun k hk => ?_) h
  cases k with
  | zero => rfl
  | succ k => exact hagree k (by omega)

noncomputable def comb (τt τf : (ℕ → Bool) → ℕ∞) (ω : ℕ → Bool) : ℕ∞ :=
  (if ω 0 then τt else τf) (tailB ω) + 1

lemma comb_ne_zero (τt τf : (ℕ → Bool) → ℕ∞) (ω : ℕ → Bool) : comb τt τf ω ≠ 0 := by
  unfold comb; simp

lemma comb_shift (τt τf : (ℕ → Bool) → ℕ∞) (b : Bool) :
    (fun ω => comb τt τf (consB b ω) - 1) = (if b then τt else τf) := by
  funext ω
  unfold comb
  simp only [consB_zero, tailB_consB]
  exact enat_add_one_sub_one _

lemma st_comb {τt τf : (ℕ → Bool) → ℕ∞} (ht : IsStoppingTime τt) (hf : IsStoppingTime τf) :
    IsStoppingTime (comb τt τf) := by
  intro n ω ω' hagree h
  cases n with
  | zero => exact absurd (by simpa using h) (comb_ne_zero τt τf ω)
  | succ m =>
    have h0 : ω 0 = ω' 0 := hagree 0 (by omega)
    have htail : ∀ k < m, tailB ω k = tailB ω' k := fun k hk => hagree (k + 1) (by omega)
    unfold comb at h ⊢
    rw [← h0]
    have h' : (if ω 0 = true then τt else τf) (tailB ω) = (m : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one] at h
      exact WithTop.add_right_cancel ENat.one_ne_top h
    have hst : IsStoppingTime (if ω 0 = true then τt else τf) := by
      split_ifs; exacts [ht, hf]
    rw [hst m _ _ htail h', Nat.cast_add, Nat.cast_one]

/-- Truncation `τ` if `τ < n`, never otherwise. -/
noncomputable def trn (τ : (ℕ → Bool) → ℕ∞) (n : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  if τ ω < n then τ ω else ⊤

lemma st_trn {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingTime τ) (n : ℕ) :
    IsStoppingTime (trn τ n) := by
  intro m ω ω' hagree h
  unfold trn at h ⊢
  split_ifs at h with h1
  · rw [hτ m ω ω' hagree h, if_pos (h ▸ h1)]
  · exact absurd h (ENat.top_ne_natCast m)

lemma trn_lt_or_top (τ : (ℕ → Bool) → ℕ∞) (n : ℕ) (ω : ℕ → Bool) :
    trn τ n ω < n ∨ trn τ n ω = ⊤ := by
  unfold trn; split_ifs with h
  · left; exact h
  · right; rfl

/-- One-step recursion of the expected reward. -/
lemma reward_step (x : ℝ) {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingTime τ) (h0 : ∀ ω, τ ω ≠ 0) :
    M.putReward K x τ = ENNReal.ofReal M.beta *
      (ENNReal.ofReal M.q * M.putReward K (x * M.u) (fun ω => τ (consB true ω) - 1) +
        ENNReal.ofReal (1 - M.q) * M.putReward K (x * M.d) (fun ω => τ (consB false ω) - 1)) := by
  rw [putReward_eq, lintegral_split M (measurable_payF M K x (st_measurable hτ))]
  simp only [payF_consB M K x _ _ (h0 _), putReward_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

lemma reward_zero (x : ℝ) : M.putReward K x (fun _ => 0) = ENNReal.ofReal (putPayoff K x) := by
  rw [putReward_eq]; simp [payF_zero]

lemma reward_top (x : ℝ) : M.putReward K x (fun _ => ⊤) = 0 := by
  rw [putReward_eq]; simp [payF_top]

lemma ofReal_cont {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal M.beta * (ENNReal.ofReal M.q * ENNReal.ofReal a +
      ENNReal.ofReal (1 - M.q) * ENNReal.ofReal b) =
      ENNReal.ofReal (M.beta * (M.q * a + (1 - M.q) * b)) := by
  have hq := q_pos M; have hq1 := q_lt_one M; have hb' := beta_pos M
  rw [ENNReal.ofReal_mul hb'.le, ENNReal.ofReal_add (mul_nonneg hq.le ha)
    (mul_nonneg (by linarith) hb), ENNReal.ofReal_mul hq.le, ENNReal.ofReal_mul (by linarith)]

/-- Upper bound: rewards of stopping times `< n` are at most `J n`. -/
lemma reward_le_J (n : ℕ) : ∀ (x : ℝ) (τ : (ℕ → Bool) → ℕ∞), 0 ≤ x → IsStoppingTime τ →
    (∀ ω, τ ω < n ∨ τ ω = ⊤) → M.putReward K x τ ≤ ENNReal.ofReal (J M K n x) := by
  induction n with
  | zero =>
    intro x τ _ _ hb
    have : τ = fun _ => ⊤ := funext fun ω => by
      rcases hb ω with h | h
      · exact absurd h (by simp)
      · exact h
    rw [this, reward_top]; simp
  | succ n ih =>
    intro x τ hx hτ hb
    rcases st_dich hτ with h0 | h0
    · have : τ = fun _ => 0 := funext h0
      rw [this, reward_zero]
      exact ENNReal.ofReal_le_ofReal (payoff_le_J M K _ x)
    · rw [reward_step M K x hτ h0]
      have hb' : ∀ b : Bool, ∀ ω, τ (consB b ω) - 1 < n ∨ τ (consB b ω) - 1 = ⊤ := by
        intro b ω
        rcases hb (consB b ω) with h | h
        · left
          cases ht : τ (consB b ω) with
          | top => rw [ht] at h; simp at h
          | coe m =>
            rw [ht] at h
            cases m with
            | zero => exact absurd ht (h0 _)
            | succ k =>
              have : ((k + 1 : ℕ) : ℕ∞) - 1 = (k : ℕ∞) := by
                rw [Nat.cast_add, Nat.cast_one]; exact enat_add_one_sub_one _
              rw [this]
              have h' : (k + 1 : ℕ) < n + 1 := by exact_mod_cast h
              exact_mod_cast (show k < n by omega)
        · right; rw [h]; rfl
      have h1 := ih (x * M.u) _ (xu_nonneg M hx) (st_shift hτ h0 true) (hb' true)
      have h2 := ih (x * M.d) _ (xd_nonneg M hx) (st_shift hτ h0 false) (hb' false)
      calc _ ≤ ENNReal.ofReal M.beta * (ENNReal.ofReal M.q * ENNReal.ofReal (J M K n (x * M.u)) +
              ENNReal.ofReal (1 - M.q) * ENNReal.ofReal (J M K n (x * M.d))) := by gcongr
        _ = ENNReal.ofReal (M.beta * (M.q * J M K n (x * M.u) + (1 - M.q) * J M K n (x * M.d))) :=
            ofReal_cont M (J_nonneg M K n _) (J_nonneg M K n _)
        _ ≤ _ := by rw [J_succ]; exact ENNReal.ofReal_le_ofReal (putT_ge_cont M K _ x)

/-- Lower bound: `J n` is attained by a stopping time. -/
lemma exists_reward_eq_J (n : ℕ) : ∀ (x : ℝ), 0 ≤ x →
    ∃ τ, IsStoppingTime τ ∧ M.putReward K x τ = ENNReal.ofReal (J M K n x) := by
  induction n with
  | zero => intro x _; exact ⟨fun _ => 0, st_const 0, reward_zero M K x⟩
  | succ n ih =>
    intro x hx
    rw [J_succ]
    unfold BinomialMarket.putT
    rcases le_total (M.beta * (M.q * J M K n (x * M.u) + (1 - M.q) * J M K n (x * M.d)))
      (putPayoff K x) with hle | hle
    · rw [max_eq_left hle]; exact ⟨fun _ => 0, st_const 0, reward_zero M K x⟩
    · rw [max_eq_right hle]
      obtain ⟨τt, ht, hrt⟩ := ih (x * M.u) (xu_nonneg M hx)
      obtain ⟨τf, hf, hrf⟩ := ih (x * M.d) (xd_nonneg M hx)
      refine ⟨comb τt τf, st_comb ht hf, ?_⟩
      rw [reward_step M K x (st_comb ht hf) (comb_ne_zero τt τf), comb_shift, comb_shift]
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [hrt, hrf]
      exact ofReal_cont M (J_nonneg M K n _) (J_nonneg M K n _)

/-- Monotone convergence along truncations. -/
lemma reward_iSup_trn (x : ℝ) {τ : (ℕ → Bool) → ℕ∞} (hτ : IsStoppingTime τ) :
    M.putReward K x τ = ⨆ n, M.putReward K x (trn τ n) := by
  simp only [putReward_eq]
  rw [← lintegral_iSup (fun n => measurable_payF M K x (st_measurable (st_trn hτ n)))]
  · congr 1
    funext ω
    unfold trn
    cases ht : τ ω with
    | top => simp [payF_top]
    | coe m =>
      apply le_antisymm
      · refine le_iSup_of_le (m + 1) ?_
        rw [if_pos (by exact_mod_cast Nat.lt_succ_self m)]
      · refine iSup_le fun n => ?_
        split_ifs
        · exact le_rfl
        · rw [payF_top]; simp
  · intro n m hnm ω
    simp only [trn]
    cases ht : τ ω with
    | top => simp
    | coe k =>
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 (by exact_mod_cast hnm)) h2
      · rw [payF_top]; simp
      · exact le_rfl

lemma sup_reward_eq (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    (⨆ τ : {τ : (ℕ → Bool) → ℕ∞ // IsStoppingTime τ}, M.putReward K x τ.1) =
      ENNReal.ofReal (Jl M K x) := by
  apply le_antisymm
  · refine iSup_le fun τ => ?_
    rw [reward_iSup_trn M K x τ.2]
    refine iSup_le fun n => ?_
    exact (reward_le_J M K n x _ hx (st_trn τ.2 n) (trn_lt_or_top τ.1 n)).trans
      (ENNReal.ofReal_le_ofReal (J_le_Jl M K hK n hx))
  · have ht : Tendsto (fun n => ENNReal.ofReal (J M K n x)) atTop (𝓝 (ENNReal.ofReal (Jl M K x))) :=
      ENNReal.tendsto_ofReal (J_tendsto M K hK hx)
    refine le_of_tendsto' ht fun n => ?_
    obtain ⟨τ, hτ, hr⟩ := exists_reward_eq_J M K n x hx
    rw [← hr]
    exact le_iSup (fun τ : {τ : (ℕ → Bool) → ℕ∞ // IsStoppingTime τ} => M.putReward K x τ.1) ⟨τ, hτ⟩

lemma perpetualPut_eq (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) : M.perpetualPut K x = Jl M K x := by
  unfold BinomialMarket.perpetualPut
  rw [sup_reward_eq M K hK hx, ENNReal.toReal_ofReal (Jl_nonneg M K hK hx)]

end BauerleRiederMDP.AmericanPut.APSol


open MeasureTheory Filter Topology
open scoped ENNReal
open FinancialDerivatives.FD04 (putPayoff)

namespace BauerleRiederMDP.AmericanPut.APSol

variable (M : BinomialMarket) (K : ℝ)

/-! ### Hitting times -/

noncomputable def hitT (P : ℕ → Prop) : ℕ∞ := sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | P k})

lemma hitT_eq_coe_iff (P : ℕ → Prop) (n : ℕ) : hitT P = n ↔ P n ∧ ∀ k < n, ¬ P k := by
  unfold hitT
  by_cases hne : {k | P k}.Nonempty
  · rw [sInf_image, ← ENat.natCast_sInf hne, Nat.cast_inj]
    constructor
    · rintro rfl
      exact ⟨Nat.sInf_mem hne, fun k hk => Nat.notMem_of_lt_sInf hk⟩
    · rintro ⟨h1, h2⟩
      apply le_antisymm (Nat.sInf_le h1)
      by_contra hlt; push Not at hlt
      exact h2 _ hlt (Nat.sInf_mem hne)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, sInf_empty]
    constructor
    · intro h; exact absurd h (ENat.top_ne_natCast n)
    · rintro ⟨h1, _⟩
      have : n ∈ ({k | P k} : Set ℕ) := h1
      rw [hne] at this; exact absurd this (Set.notMem_empty n)

lemma hitT_eq_top_iff (P : ℕ → Prop) : hitT P = ⊤ ↔ ∀ k, ¬ P k := by
  unfold hitT
  rw [sInf_eq_top]
  constructor
  · intro h k hk; exact ENat.top_ne_natCast k (h k ⟨k, hk, rfl⟩).symm
  · rintro h _ ⟨k, hk, rfl⟩; exact absurd hk (h k)

lemma hitT_zero (P : ℕ → Prop) (h : P 0) : hitT P = 0 := by
  rw [← Nat.cast_zero, hitT_eq_coe_iff]; exact ⟨h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

lemma hitT_succ (P : ℕ → Prop) (h : ¬ P 0) : hitT P = hitT (fun k => P (k + 1)) + 1 := by
  cases hs : hitT (fun k => P (k + 1)) with
  | top =>
    rw [hitT_eq_top_iff] at hs
    rw [top_add, hitT_eq_top_iff]
    intro k; cases k with
    | zero => exact h
    | succ k => exact hs k
  | coe m =>
    rw [hitT_eq_coe_iff] at hs
    have : (m : ℕ∞) + 1 = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [this, hitT_eq_coe_iff]
    refine ⟨hs.1, fun k hk => ?_⟩
    cases k with
    | zero => exact h
    | succ k => exact hs.2 k (by omega)

/-! ### Stationary policy time -/

variable (A : Set ℝ)

lemma policyTime_eq (x : ℝ) (ω : ℕ → Bool) :
    M.policyTime x (fun _ => A) ω = hitT (fun k => M.stock x k ω ∈ A) := rfl

lemma st_policyTime (x : ℝ) : IsStoppingTime (M.policyTime x (fun _ => A)) := by
  intro n ω ω' hagree h
  rw [policyTime_eq, hitT_eq_coe_iff] at h ⊢
  refine ⟨?_, fun k hk => ?_⟩
  · rw [← stock_congr M x n hagree]; exact h.1
  · rw [← stock_congr M x k (fun j hj => hagree j (by omega))]; exact h.2 k hk

lemma policyTime_mem {x : ℝ} (hx : x ∈ A) (ω : ℕ → Bool) : M.policyTime x (fun _ => A) ω = 0 := by
  rw [policyTime_eq]; apply hitT_zero; rw [stock_zero]; exact hx

lemma policyTime_consB {x : ℝ} (hx : x ∉ A) (b : Bool) (ω : ℕ → Bool) :
    M.policyTime x (fun _ => A) (consB b ω) =
      M.policyTime (x * (if b then M.u else M.d)) (fun _ => A) ω + 1 := by
  rw [policyTime_eq, policyTime_eq, hitT_succ _ (by rw [stock_zero]; exact hx)]
  simp only [stock_consB]

noncomputable def TA (n : ℕ) : ℝ → ℝ := (M.exerciseT K A)^[n] (fun _ => 0)

lemma TA_succ (n : ℕ) : TA M K A (n + 1) = M.exerciseT K A (TA M K A n) := by
  unfold TA; rw [Function.iterate_succ_apply']

lemma exT_nonneg {v : ℝ → ℝ} (hv : ∀ y, 0 ≤ y → 0 ≤ v y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ M.exerciseT K A v x := by
  unfold BinomialMarket.exerciseT
  split_ifs
  · exact payoff_nonneg K x
  · have hq := q_pos M; have hq1 := q_lt_one M; have hb := beta_pos M
    have := hv _ (xu_nonneg M hx); have := hv _ (xd_nonneg M hx)
    apply mul_nonneg hb.le
    exact add_nonneg (mul_nonneg hq.le (by assumption)) (mul_nonneg (by linarith) (by assumption))

lemma TA_nonneg (n : ℕ) : ∀ x, 0 ≤ x → 0 ≤ TA M K A n x := by
  induction n with
  | zero => intro x _; exact le_rfl
  | succ n ih => intro x hx; rw [TA_succ]; exact exT_nonneg M K A ih hx

lemma exT_mono {v w : ℝ → ℝ} (h : ∀ y, 0 ≤ y → v y ≤ w y) {x : ℝ} (hx : 0 ≤ x) :
    M.exerciseT K A v x ≤ M.exerciseT K A w x := by
  unfold BinomialMarket.exerciseT
  split_ifs
  · exact le_rfl
  · exact cont_mono M h hx

lemma exT_le_putT (v : ℝ → ℝ) (x : ℝ) : M.exerciseT K A v x ≤ M.putT K v x := by
  unfold BinomialMarket.exerciseT
  split_ifs
  · exact putT_ge_payoff M K v x
  · exact putT_ge_cont M K v x

lemma TA_mono_succ (n : ℕ) : ∀ x, 0 ≤ x → TA M K A n x ≤ TA M K A (n + 1) x := by
  induction n with
  | zero => intro x hx; rw [TA_succ]; exact exT_nonneg M K A (fun _ _ => le_rfl) hx
  | succ n ih =>
    intro x hx
    have := exT_mono M K A ih hx
    rwa [← TA_succ, ← TA_succ] at this

lemma TA_mono {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : 0 ≤ x) : TA M K A m x ≤ TA M K A n x := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (TA_mono_succ M K A _ x hx)

lemma TA_le_Jl (hK : 0 ≤ K) (n : ℕ) : ∀ x, 0 ≤ x → TA M K A n x ≤ Jl M K x := by
  induction n with
  | zero => intro x hx; exact Jl_nonneg M K hK hx
  | succ n ih =>
    intro x hx
    rw [TA_succ]
    exact (exT_le_putT M K A _ x).trans ((putT_mono M K ih hx).trans (Jl_fixed M K hK hx).le)

lemma TA_tendsto (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => TA M K A n x) atTop (𝓝 (⨆ n, TA M K A n x)) :=
  tendsto_atTop_ciSup (fun _ _ h => TA_mono M K A h hx)
    ⟨Jl M K x, by rintro _ ⟨n, rfl⟩; exact TA_le_Jl M K A hK n x hx⟩

lemma exerciseValue_eq (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    M.exerciseValue K A x = ⨆ n, TA M K A n x :=
  (TA_tendsto M K A hK hx).limUnder_eq

lemma exerciseValue_le_Jl (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    M.exerciseValue K A x ≤ Jl M K x := by
  rw [exerciseValue_eq M K A hK hx]
  exact ciSup_le fun n => TA_le_Jl M K A hK n x hx

lemma enat_lt_succ_iff (t : ℕ∞) (n : ℕ) : t + 1 < ((n + 1 : ℕ) : ℕ∞) ↔ t < n := by
  cases t with
  | top => simp
  | coe m => norm_cast; omega

lemma reward_trn_policy (n : ℕ) : ∀ x, 0 ≤ x →
    M.putReward K x (trn (M.policyTime x (fun _ => A)) n) = ENNReal.ofReal (TA M K A n x) := by
  induction n with
  | zero =>
    intro x _
    have : trn (M.policyTime x (fun _ => A)) 0 = fun _ => ⊤ := by
      funext ω; unfold trn; rw [if_neg (by simp)]
    rw [this, reward_top]; simp [TA]
  | succ n ih =>
    intro x hx
    by_cases hA : x ∈ A
    · have : trn (M.policyTime x (fun _ => A)) (n + 1) = fun _ => 0 := by
        funext ω; unfold trn; rw [policyTime_mem M A hA, if_pos (by exact_mod_cast Nat.succ_pos n)]
      rw [this, reward_zero, TA_succ]
      unfold BinomialMarket.exerciseT; rw [if_pos hA]
    · have hst := st_trn (st_policyTime M A x) (n + 1)
      have h0 : ∀ ω, trn (M.policyTime x (fun _ => A)) (n + 1) ω ≠ 0 := by
        intro ω
        unfold trn
        split_ifs
        · intro h
          rw [← Nat.cast_zero, policyTime_eq, hitT_eq_coe_iff] at h
          exact hA (by rw [stock_zero] at h; exact h.1)
        · simp
      have hshift : ∀ b : Bool, (fun ω => trn (M.policyTime x (fun _ => A)) (n + 1) (consB b ω) - 1) =
          trn (M.policyTime (x * (if b then M.u else M.d)) (fun _ => A)) n := by
        intro b; funext ω
        unfold trn
        rw [policyTime_consB M A hA]
        by_cases hlt : M.policyTime (x * (if b then M.u else M.d)) (fun _ => A) ω < n
        · rw [if_pos ((enat_lt_succ_iff _ n).2 hlt), if_pos hlt]; exact enat_add_one_sub_one _
        · rw [if_neg (fun h => hlt ((enat_lt_succ_iff _ n).1 h)), if_neg hlt]; rfl
      rw [reward_step M K x hst h0, hshift, hshift]
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [ih _ (xu_nonneg M hx), ih _ (xd_nonneg M hx),
        ofReal_cont M (TA_nonneg M K A n _ (xu_nonneg M hx)) (TA_nonneg M K A n _ (xd_nonneg M hx)),
        TA_succ]
      unfold BinomialMarket.exerciseT; rw [if_neg hA]

lemma reward_policy (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    M.putReward K x (M.policyTime x (fun _ => A)) = ENNReal.ofReal (M.exerciseValue K A x) := by
  rw [reward_iSup_trn M K x (st_policyTime M A x)]
  simp only [reward_trn_policy M K A _ x hx]
  rw [exerciseValue_eq M K A hK hx]
  refine tendsto_nhds_unique (tendsto_atTop_iSup ?_) (ENNReal.tendsto_ofReal (TA_tendsto M K A hK hx))
  intro m n h; exact ENNReal.ofReal_le_ofReal (TA_mono M K A h hx)

end BauerleRiederMDP.AmericanPut.APSol


open MeasureTheory Filter Topology
open scoped ENNReal
open FinancialDerivatives.FD04 (putPayoff)

namespace BauerleRiederMDP.AmericanPut.APSol

lemma exerciseRegion_eq (M : BinomialMarket) (K : ℝ) (hK : 0 ≤ K) :
    M.exerciseRegion K = {x : ℝ | 0 ≤ x ∧ Jl M K x = putPayoff K x} := by
  ext x
  simp only [BinomialMarket.exerciseRegion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [← perpetualPut_eq M K hK hx]; exact h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [perpetualPut_eq M K hK hx]; exact h⟩

lemma part_e (M : BinomialMarket) (K : ℝ) (hK : 0 < K) (hd : M.d < 1) :
    ∃ xstar ∈ Set.Icc (0 : ℝ) K, M.exerciseRegion K = {x : ℝ | 0 ≤ x ∧ x ≤ xstar} := by
  rw [exerciseRegion_eq M K hK.le]
  set E : Set ℝ := {x : ℝ | 0 ≤ x ∧ Jl M K x = putPayoff K x} with hE
  have h0 : (0 : ℝ) ∈ E := by
    refine ⟨le_rfl, le_antisymm ?_ (payoff_le_Jl M K hK.le le_rfl)⟩
    rw [payoff_zero, max_eq_left hK.le]; exact Jl_le_K M K hK.le le_rfl
  have hlt : ∀ x ∈ E, x < K := by
    rintro x ⟨hx, h⟩
    by_contra hge; push Not at hge
    have : putPayoff K x = 0 := by unfold putPayoff; exact max_eq_right (by linarith)
    have := Jl_pos M K hK hd hx
    linarith
  -- downward closed
  have hdown : ∀ y ∈ E, ∀ x, 0 ≤ x → x ≤ y → x ∈ E := by
    rintro y ⟨hy, h⟩ x hx hxy
    have hyK := hlt y ⟨hy, h⟩
    have hgy : putPayoff K y = K - y := by unfold putPayoff; exact max_eq_left (by linarith)
    have h1 := Jl_add_id M K hK.le hx hxy
    refine ⟨hx, le_antisymm ?_ (payoff_le_Jl M K hK.le hx)⟩
    have : K - x ≤ putPayoff K x := le_max_left _ _
    linarith
  have hbdd : BddAbove E := ⟨K, fun x hx => (hlt x hx).le⟩
  set xs := sSup E with hxs
  have hxs0 : 0 ≤ xs := le_csSup hbdd h0
  have hxsK : xs ≤ K := csSup_le ⟨0, h0⟩ fun x hx => (hlt x hx).le
  have hmem : xs ∈ E := by
    refine ⟨hxs0, le_antisymm ?_ (payoff_le_Jl M K hK.le hxs0)⟩
    have hg : putPayoff K xs = K - xs := by unfold putPayoff; exact max_eq_left (by linarith)
    rw [hg]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨y, hyE, hy⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show xs - ε < xs by linarith)
    have hyx : y ≤ xs := le_csSup hbdd hyE
    have h1 := Jl_anti M K hK.le hyE.1 hyx
    have hyK := hlt y hyE
    have : Jl M K y = K - y := by
      rw [hyE.2]; unfold putPayoff; exact max_eq_left (by linarith)
    linarith
  refine ⟨xs, ⟨hxs0, hxsK⟩, ?_⟩
  ext x
  constructor
  · intro hx; exact ⟨hx.1, le_csSup hbdd hx⟩
  · rintro ⟨hx, hxle⟩; exact hdown xs hmem x hx hxle

end BauerleRiederMDP.AmericanPut.APSol

open BauerleRiederMDP.AmericanPut BauerleRiederMDP.AmericanPut.APSol in
theorem thm_11_1_3_full (M : BinomialMarket) (K : ℝ) (hK : 0 < K) :
    -- a)
    (∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ => ((M.putT K)^[n] (putPayoff K)) x) atTop (𝓝 (M.perpetualPut K x))) ∧
    -- b)
    ((∀ x : ℝ, 0 ≤ x → M.perpetualPut K x = M.putT K (M.perpetualPut K) x) ∧
      ∀ x : ℝ, 0 ≤ x → 0 ≤ M.perpetualPut K x ∧ M.perpetualPut K x ≤ K) ∧
    -- c)
    ((∀ x : ℝ, 0 ≤ x → putPayoff K x ≤ M.perpetualPut K x ∧
        M.beta * (M.q * M.perpetualPut K (x * M.u) + (1 - M.q) * M.perpetualPut K (x * M.d)) ≤
          M.perpetualPut K x) ∧
      ∀ v : ℝ → ℝ, (∀ x : ℝ, 0 ≤ x → putPayoff K x ≤ v x ∧
          M.beta * (M.q * v (x * M.u) + (1 - M.q) * v (x * M.d)) ≤ v x) →
        ∀ x : ℝ, 0 ≤ x → M.perpetualPut K x ≤ v x) ∧
    -- d)
    ((∀ x : ℝ, 0 ≤ x → M.putT K (M.exerciseValue K (M.exerciseRegion K)) x ≤
        M.exerciseValue K (M.exerciseRegion K) x) →
      ∀ x : ℝ, 0 ≤ x → M.perpetualPut K x = M.exerciseValue K (M.exerciseRegion K) x ∧
        IsStoppingTime (M.policyTime x (fun _ => M.exerciseRegion K)) ∧
        M.putReward K x (M.policyTime x (fun _ => M.exerciseRegion K)) =
          ⨆ τ : {τ : (ℕ → Bool) → ℕ∞ // IsStoppingTime τ}, M.putReward K x τ.1) ∧
    -- e) (corrected: `d < 1`)
    (M.d < 1 → ∃ xstar ∈ Set.Icc (0 : ℝ) K,
      M.exerciseRegion K = {x : ℝ | 0 ≤ x ∧ x ≤ xstar}) := by
  have hK0 := hK.le
  have hP : ∀ x, 0 ≤ x → M.perpetualPut K x = Jl M K x := fun x hx => perpetualPut_eq M K hK0 hx
  have hfix : ∀ x, 0 ≤ x → M.putT K (M.perpetualPut K) x = Jl M K x := fun x hx => by
    rw [putT_congr M K hP hx]; exact Jl_fixed M K hK0 hx
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, part_e M K hK⟩
  · intro x hx
    rw [hP x hx.le]
    exact J_tendsto M K hK0 hx.le
  · intro x hx; rw [hfix x hx, hP x hx]
  · intro x hx; rw [hP x hx]; exact ⟨Jl_nonneg M K hK0 hx, Jl_le_K M K hK0 hx⟩
  · intro x hx
    rw [hP x hx, ← hfix x hx]
    exact ⟨putT_ge_payoff M K _ x, putT_ge_cont M K _ x⟩
  · intro v hv x hx
    rw [hP x hx]; exact Jl_le_SHM M K hK0 hv hx
  · intro H x hx
    set A := M.exerciseRegion K
    have hshm : IsSHM M K (M.exerciseValue K A) := fun y hy =>
      ⟨(putT_ge_payoff M K _ y).trans (H y hy), (putT_ge_cont M K _ y).trans (H y hy)⟩
    have heq : M.perpetualPut K x = M.exerciseValue K A x := by
      rw [hP x hx]
      exact le_antisymm (Jl_le_SHM M K hK0 hshm hx) (exerciseValue_le_Jl M K A hK0 hx)
    refine ⟨heq, st_policyTime M A x, ?_⟩
    rw [reward_policy M K A hK0 hx, ← heq, hP x hx, sup_reward_eq M K hK0 hx]


open MeasureTheory Filter Topology
open scoped ENNReal
open FinancialDerivatives.FD04 (putPayoff)

namespace BauerleRiederMDP.AmericanPut.EXSol

open BauerleRiederMDP.AmericanPut.APSol

noncomputable def Pex (K x : ℝ) : ℝ := if x ≤ K / 2 then K - x else K ^ 2 / (4 * x)

def Lat (K : ℝ) : Set ℝ := {x : ℝ | ∃ k : ℤ, x = K * (2 : ℝ) ^ k}

def FP (K : ℝ) (L : Set ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x ∈ L, w x = max (K - x) (2 / 5 * (w (2 * x) + w (1 / 2 * x)))

variable {K : ℝ}

lemma lat_pos (hK : 0 < K) {x : ℝ} (hx : x ∈ Lat K) : 0 < x := by
  obtain ⟨k, rfl⟩ := hx; positivity

lemma lat_two (x : ℝ) (hx : x ∈ Lat K) : 2 * x ∈ Lat K := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k + 1, by rw [zpow_add_one₀ (by norm_num)]; ring⟩

lemma lat_half (x : ℝ) (hx : x ∈ Lat K) : 1 / 2 * x ∈ Lat K := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k - 1, by rw [zpow_sub_one₀ (by norm_num)]; ring⟩

lemma lat_cases (hK : 0 < K) {x : ℝ} (hx : x ∈ Lat K) :
    x ≤ K / 4 ∨ x = K / 2 ∨ x = K ∨ 2 * K ≤ x := by
  obtain ⟨k, rfl⟩ := hx
  rcases (show k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ 1 ≤ k by omega) with h | h | h | h
  · left
    have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h
    have h2 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h2] at this
    nlinarith
  · right; left; subst h; norm_num; ring
  · right; right; left; subst h; simp
  · right; right; right
    have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) h
    norm_num at this
    nlinarith

lemma Pex_nonneg (hK : 0 < K) {x : ℝ} (hx : 0 < x) : 0 ≤ Pex K x := by
  unfold Pex; split_ifs with h
  · linarith
  · positivity

lemma Pex_le (hK : 0 < K) {x : ℝ} (hx : 0 < x) : Pex K x ≤ K := by
  unfold Pex; split_ifs with h
  · linarith
  · push Not at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma Pex_FP (hK : 0 < K) : FP K (Lat K) (Pex K) := by
  intro x hx
  have hx0 := lat_pos hK hx
  rcases lat_cases hK hx with h | h | h | h
  · unfold Pex
    rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]
    rw [max_eq_left (by linarith)]
  · subst h
    unfold Pex
    rw [if_pos le_rfl, if_neg (by linarith), if_pos (by linarith)]
    rw [max_eq_left]
    field_simp
    nlinarith
  · rw [h]
    unfold Pex
    rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
    rw [max_eq_right]
    · field_simp; ring
    · have : 0 ≤ K ^ 2 / (4 * (2 * K)) := by positivity
      linarith
  · unfold Pex
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    have e : 2 / 5 * (K ^ 2 / (4 * (2 * x)) + K ^ 2 / (4 * (1 / 2 * x))) = K ^ 2 / (4 * x) := by
      field_simp; ring
    rw [e, max_eq_right]
    have : 0 ≤ K ^ 2 / (4 * x) := by positivity
    linarith

lemma Pex_bdd (hK : 0 < K) {x : ℝ} (hx : x ∈ Lat K) : |Pex K x| ≤ K := by
  have hx0 := lat_pos hK hx
  rw [abs_of_nonneg (Pex_nonneg hK hx0)]; exact Pex_le hK hx0

/-- Uniqueness of bounded solutions (contraction with factor 4/5). -/
lemma FP_unique {w v : ℝ → ℝ} {C C' : ℝ} (hw : FP K (Lat K) w) (hv : FP K (Lat K) v)
    (hCw : ∀ x ∈ Lat K, |w x| ≤ C) (hCv : ∀ x ∈ Lat K, |v x| ≤ C') :
    ∀ x ∈ Lat K, w x = v x := by
  have key : ∀ n : ℕ, ∀ x ∈ Lat K, |w x - v x| ≤ (4 / 5 : ℝ) ^ n * (C + C') := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [pow_zero, one_mul]
      calc |w x - v x| ≤ |w x| + |v x| := abs_sub _ _
        _ ≤ C + C' := add_le_add (hCw x hx) (hCv x hx)
    | succ n ih =>
      intro x hx
      rw [hw x hx, hv x hx]
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      have h1 := ih _ (lat_two x hx)
      have h2 := ih _ (lat_half x hx)
      have hD : 0 ≤ (4 / 5 : ℝ) ^ n * (C + C') := (abs_nonneg _).trans (ih x hx)
      apply max_le
      · simp only [sub_self, abs_zero]
        have e : (4 / 5 : ℝ) ^ (n + 1) * (C + C') = 4 / 5 * ((4 / 5) ^ n * (C + C')) := by ring
        rw [e]; linarith
      · have : 2 / 5 * (w (2 * x) + w (1 / 2 * x)) - 2 / 5 * (v (2 * x) + v (1 / 2 * x)) =
            2 / 5 * ((w (2 * x) - v (2 * x)) + (w (1 / 2 * x) - v (1 / 2 * x))) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        have := abs_add_le (w (2 * x) - v (2 * x)) (w (1 / 2 * x) - v (1 / 2 * x))
        rw [pow_succ]
        nlinarith
  intro x hx
  have ht : Tendsto (fun n : ℕ => (4 / 5 : ℝ) ^ n * (C + C')) atTop (𝓝 (0 * (C + C'))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at ht
  have : |w x - v x| ≤ 0 := ge_of_tendsto' ht (fun n => key n x hx)
  have := abs_nonneg (w x - v x)
  have h0 : |w x - v x| = 0 := by linarith
  rw [abs_eq_zero, sub_eq_zero] at h0
  exact h0

variable (M : BinomialMarket)

lemma beta_eq (hi : M.i = 1 / 4) : M.beta = 4 / 5 := by
  unfold BinomialMarket.beta; rw [hi]; norm_num

lemma q_eq (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2) : M.q = 1 / 2 := by
  unfold BinomialMarket.q; rw [hi, hu, hd]; norm_num

lemma P_FP (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2) (hK : 0 < K) :
    FP K (Lat K) (M.perpetualPut K) := by
  intro x hx
  have hx0 := (lat_pos hK hx).le
  have e := (Jl_fixed M K hK.le hx0).symm
  rw [perpetualPut_eq M K hK.le hx0, perpetualPut_eq M K hK.le (by linarith : 0 ≤ 2 * x),
    perpetualPut_eq M K hK.le (by linarith : 0 ≤ 1 / 2 * x), e]
  unfold BinomialMarket.putT putPayoff
  rw [beta_eq M hi, q_eq M hi hu hd, hu, hd, mul_comm x 2, mul_comm x (1 / 2)]
  have ha := Jl_nonneg M K hK.le (by linarith : 0 ≤ 2 * x)
  have hb := Jl_nonneg M K hK.le (by linarith : 0 ≤ 1 / 2 * x)
  have e2 : 4 / 5 * (1 / 2 * Jl M K (2 * x) + (1 - 1 / 2) * Jl M K (1 / 2 * x)) =
      2 / 5 * (Jl M K (2 * x) + Jl M K (1 / 2 * x)) := by ring
  rw [e2, max_assoc, max_eq_right (by positivity :
    (0 : ℝ) ≤ 2 / 5 * (Jl M K (2 * x) + Jl M K (1 / 2 * x)))]

lemma P_bdd (hK : 0 < K) {x : ℝ} (hx : x ∈ Lat K) : |M.perpetualPut K x| ≤ K := by
  have hx0 := (lat_pos hK hx).le
  rw [perpetualPut_eq M K hK.le hx0, abs_of_nonneg (Jl_nonneg M K hK.le hx0)]
  exact Jl_le_K M K hK.le hx0

lemma P_eq_Pex (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2) (hK : 0 < K) :
    ∀ x ∈ Lat K, M.perpetualPut K x = Pex K x :=
  FP_unique (P_FP M hi hu hd hK) (Pex_FP hK) (fun x hx => P_bdd M hK hx) (fun x hx => Pex_bdd hK hx)

lemma region_iff (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2) (hK : 0 < K) :
    ∀ x ∈ Lat K, (x ∈ M.exerciseRegion K ↔ x ≤ K / 2) := by
  intro x hx
  have hx0 := lat_pos hK hx
  unfold BinomialMarket.exerciseRegion
  simp only [Set.mem_ofPred_eq]
  rw [P_eq_Pex M hi hu hd hK x hx]
  unfold Pex putPayoff
  constructor
  · rintro ⟨_, h⟩
    by_contra hc
    rw [if_neg hc] at h
    push Not at hc
    have hxK : K ≤ x := by
      rcases lat_cases hK hx with h' | h' | h' | h' <;> [linarith; linarith; linarith; linarith]
    rw [max_eq_right (by linarith)] at h
    have : 0 < K ^ 2 / (4 * x) := by positivity
    linarith
  · intro h
    refine ⟨hx0.le, ?_⟩
    rw [if_pos h, max_eq_left (by linarith)]

/-- The policy `Iic (K/2)` has value `Pex` on the lattice. -/
lemma exerciseValue_eq_Pex (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2) (hK : 0 < K) :
    ∀ x ∈ Lat K, M.exerciseValue K (Set.Iic (K / 2)) x = Pex K x := by
  set A : Set ℝ := Set.Iic (K / 2)
  have key : ∀ n : ℕ, ∀ x ∈ Lat K, |Pex K x - TA M K A n x| ≤ (4 / 5 : ℝ) ^ n * K := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [pow_zero, one_mul, TA, Function.iterate_zero, id, sub_zero]
      exact Pex_bdd hK hx
    | succ n ih =>
      intro x hx
      have hx0 := lat_pos hK hx
      rw [TA_succ]
      unfold BinomialMarket.exerciseT
      by_cases hA : x ∈ A
      · rw [if_pos hA]
        have hA' : x ≤ K / 2 := hA
        unfold Pex putPayoff
        rw [if_pos hA', max_eq_left (by linarith), sub_self, abs_zero]
        positivity
      · rw [if_neg hA]
        have hA' : ¬ x ≤ K / 2 := hA
        have hxK : K ≤ x := by
          rcases lat_cases hK hx with h' | h' | h' | h' <;> [exact absurd (by linarith) hA';
            exact absurd (by linarith) hA'; linarith; linarith]
        have hfp := Pex_FP hK x hx
        have hc : 0 ≤ 2 / 5 * (Pex K (2 * x) + Pex K (1 / 2 * x)) := by
          have := Pex_nonneg hK (lat_pos hK (lat_two x hx))
          have := Pex_nonneg hK (lat_pos hK (lat_half x hx))
          positivity
        rw [max_eq_right (by linarith)] at hfp
        rw [hfp, beta_eq M hi, q_eq M hi hu hd, hu, hd, mul_comm x 2, mul_comm x (1 / 2)]
        have h1 := ih _ (lat_two x hx)
        have h2 := ih _ (lat_half x hx)
        have : 2 / 5 * (Pex K (2 * x) + Pex K (1 / 2 * x)) -
            4 / 5 * (1 / 2 * TA M K A n (2 * x) + (1 - 1 / 2) * TA M K A n (1 / 2 * x)) =
            2 / 5 * ((Pex K (2 * x) - TA M K A n (2 * x)) +
              (Pex K (1 / 2 * x) - TA M K A n (1 / 2 * x))) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        have := abs_add_le (Pex K (2 * x) - TA M K A n (2 * x))
          (Pex K (1 / 2 * x) - TA M K A n (1 / 2 * x))
        rw [pow_succ]
        nlinarith
  intro x hx
  have hx0 := (lat_pos hK hx).le
  rw [exerciseValue_eq M K A hK.le hx0]
  have ht : Tendsto (fun n => TA M K A n x) atTop (𝓝 (Pex K x)) := by
    have hz : Tendsto (fun n : ℕ => (4 / 5 : ℝ) ^ n * K) atTop (𝓝 (0 * K)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hz
    rw [Real.norm_eq_abs, abs_sub_comm]; exact key n x hx
  exact tendsto_nhds_unique (TA_tendsto M K A hK.le hx0) ht

lemma policy_optimal (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2) (hK : 0 < K) :
    ∀ x ∈ Lat K, IsStoppingTime (M.policyTime x (fun _ => Set.Iic (K / 2))) ∧
      M.putReward K x (M.policyTime x (fun _ => Set.Iic (K / 2))) =
        ⨆ τ : {τ : (ℕ → Bool) → ℕ∞ // IsStoppingTime τ}, M.putReward K x τ.1 := by
  intro x hx
  have hx0 := (lat_pos hK hx).le
  refine ⟨st_policyTime M _ x, ?_⟩
  rw [reward_policy M K _ hK.le hx0, exerciseValue_eq_Pex M hi hu hd hK x hx,
    sup_reward_eq M K hK.le hx0, ← perpetualPut_eq M K hK.le hx0, P_eq_Pex M hi hu hd hK x hx]

/-! ### Almost sure finiteness of `τ*` -/

lemma never_measurable (A : Set ℝ) (y : ℝ) :
    MeasurableSet {ω | M.policyTime y (fun _ => A) ω = ⊤} :=
  (st_measurable (st_policyTime M A y)) (measurableSet_singleton ⊤)

lemma never_mem {A : Set ℝ} {y : ℝ} (hy : y ∈ A) :
    M.pathLaw {ω | M.policyTime y (fun _ => A) ω = ⊤} = 0 := by
  have : {ω | M.policyTime y (fun _ => A) ω = ⊤} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [policyTime_mem M A hy]; simp
  rw [this, measure_empty]

lemma never_split {A : Set ℝ} {y : ℝ} (hy : y ∉ A) :
    M.pathLaw {ω | M.policyTime y (fun _ => A) ω = ⊤} =
      ENNReal.ofReal M.q * M.pathLaw {ω | M.policyTime (y * M.u) (fun _ => A) ω = ⊤} +
      ENNReal.ofReal (1 - M.q) * M.pathLaw {ω | M.policyTime (y * M.d) (fun _ => A) ω = ⊤} := by
  rw [← lintegral_indicator_one (never_measurable M A y),
    ← lintegral_indicator_one (never_measurable M A (y * M.u)),
    ← lintegral_indicator_one (never_measurable M A (y * M.d)),
    lintegral_split M (measurable_one.indicator (never_measurable M A y))]
  have key : ∀ (b : Bool) (ω : ℕ → Bool),
      Set.indicator {ω | M.policyTime y (fun _ => A) ω = ⊤} (1 : (ℕ → Bool) → ℝ≥0∞) (consB b ω) =
      Set.indicator {ω | M.policyTime (y * (if b then M.u else M.d)) (fun _ => A) ω = ⊤}
        (1 : (ℕ → Bool) → ℝ≥0∞) ω := by
    intro b ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, policyTime_consB M A hy]
    simp
  simp only [key, if_true, Bool.false_eq_true, if_false]

lemma never_zero (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2) (hK : 0 < K) :
    ∀ x : ℝ, 0 ≤ x →
      M.pathLaw {ω | M.policyTime x (fun _ => Set.Iic (K / 2)) ω = ⊤} = 0 := by
  set A : Set ℝ := Set.Iic (K / 2)
  let h : ℝ → ℝ := fun y => (M.pathLaw {ω | M.policyTime y (fun _ => A) ω = ⊤}).toReal
  have hle : ∀ y, h y ≤ 1 := fun y => by
    simp only [h]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hnn : ∀ y, 0 ≤ h y := fun y => ENNReal.toReal_nonneg
  have hrec : ∀ y, y ∉ A → h y = 1 / 2 * h (y * 2) + 1 / 2 * h (y * (1 / 2)) := by
    intro y hy
    simp only [h]
    rw [never_split M hy, q_eq M hi hu hd, hu, hd]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  intro x hx
  by_cases hxA : x ∈ A
  · exact never_mem M hxA
  have hxA' : K / 2 < x := by simpa [A] using hxA
  -- find the first level below K/2
  have hex : ∃ m : ℕ, x / 2 ^ m ≤ K / 2 := by
    have ht : Tendsto (fun m : ℕ => x * (1 / 2 : ℝ) ^ m) atTop (𝓝 (x * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at ht
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < K / 2))).exists
    exact ⟨m, by rw [div_eq_mul_inv, ← inv_pow]; rw [one_div] at hm; linarith⟩
  classical
  let m := Nat.find hex
  have hm : x / 2 ^ m ≤ K / 2 := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    have := hm; rw [h0, pow_zero, div_one] at this; linarith
  have hmin : ¬ x / 2 ^ (m - 1) ≤ K / 2 := Nat.find_min hex (by omega)
  let z : ℕ → ℝ := fun j => x / 2 ^ m * 2 ^ j
  have hz1 : z 1 = x / 2 ^ (m - 1) := by
    simp only [z]
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]; field_simp
  have hzmono : ∀ j, 1 ≤ j → z 1 ≤ z j := by
    intro j hj
    simp only [z]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hznot : ∀ j, 1 ≤ j → z j ∉ A := by
    intro j hj hA
    have : z j ≤ K / 2 := hA
    have := hzmono j hj
    rw [hz1] at this
    exact hmin (by linarith)
  let a : ℕ → ℝ := fun j => h (z j)
  have ha0 : a 0 = 0 := by
    simp only [a, h, z, pow_zero, mul_one]
    rw [never_mem M (show x / 2 ^ m ∈ A from hm)]; rfl
  have harec : ∀ j, a (j + 2) = 2 * a (j + 1) - a j := by
    intro j
    have := hrec (z (j + 1)) (hznot (j + 1) (by omega))
    have e1 : z (j + 1) * 2 = z (j + 2) := by simp only [z]; ring
    have e2 : z (j + 1) * (1 / 2) = z j := by simp only [z]; ring
    rw [e1, e2] at this
    simp only [a]
    linarith
  have hlin : ∀ j, a j = j * a 1 ∧ a (j + 1) = (j + 1) * a 1 := by
    intro j
    induction j with
    | zero => simp [ha0]
    | succ j ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [harec, ih.2, ih.1]; push_cast; ring
  have ha1 : a 1 = 0 := by
    by_contra hne
    have hpos : 0 < a 1 := lt_of_le_of_ne (hnn _) (Ne.symm hne)
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / a 1)
    have h1 := (hlin j).1
    have h2 : a j ≤ 1 := hle _
    rw [div_lt_iff₀ hpos] at hj
    linarith
  have ham : a m = 0 := by rw [(hlin m).1, ha1, mul_zero]
  have hzm : z m = x := by simp only [z]; field_simp
  simp only [a, hzm, h] at ham
  rcases (ENNReal.toReal_eq_zero_iff _).1 ham with h0 | htop
  · exact h0
  · exact absurd htop (measure_ne_top _ _)

end BauerleRiederMDP.AmericanPut.EXSol

open BauerleRiederMDP.AmericanPut BauerleRiederMDP.AmericanPut.EXSol in
theorem solution (M : BinomialMarket) (hi : M.i = 1 / 4) (hu : M.u = 2) (hd : M.d = 1 / 2)
    (K : ℝ) (hK : 0 < K) :
    let Pex : ℝ → ℝ := fun x => if x ≤ K / 2 then K - x else K ^ 2 / (4 * x)
    let L : Set ℝ := {x : ℝ | ∃ k : ℤ, x = K * (2 : ℝ) ^ k}
    (M.beta = 4 / 5 ∧ M.q = 1 / 2) ∧
    (∀ x ∈ L, Pex x = max (K - x) (2 / 5 * (Pex (2 * x) + Pex (1 / 2 * x)))) ∧
    (∀ w : ℝ → ℝ, (∃ C : ℝ, ∀ x ∈ L, |w x| ≤ C) →
      (∀ x ∈ L, w x = max (K - x) (2 / 5 * (w (2 * x) + w (1 / 2 * x)))) → ∀ x ∈ L, w x = Pex x) ∧
    (∀ x ∈ L, M.perpetualPut K x = Pex x) ∧
    (∀ x ∈ L, (x ∈ M.exerciseRegion K ↔ x ≤ K / 2)) ∧
    (∀ x ∈ L, IsStoppingTime (M.policyTime x (fun _ => Set.Iic (K / 2))) ∧
      M.putReward K x (M.policyTime x (fun _ => Set.Iic (K / 2))) =
        ⨆ τ : {τ : (ℕ → Bool) → ℕ∞ // IsStoppingTime τ}, M.putReward K x τ.1) ∧
    (∀ x : ℝ, 0 ≤ x → M.pathLaw {ω | M.policyTime x (fun _ => Set.Iic (K / 2)) ω = ⊤} = 0) := by
  intro Pex' L
  refine ⟨⟨beta_eq M hi, q_eq M hi hu hd⟩, Pex_FP hK, ?_, P_eq_Pex M hi hu hd hK,
    region_iff M hi hu hd hK, policy_optimal M hi hu hd hK, never_zero M hi hu hd hK⟩
  rintro w ⟨C, hC⟩ hw
  exact FP_unique hw (Pex_FP hK) hC (fun x hx => Pex_bdd hK hx)
