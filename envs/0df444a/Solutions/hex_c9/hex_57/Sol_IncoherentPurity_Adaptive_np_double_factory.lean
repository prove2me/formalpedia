-- Prove2me | solution 1 for IncoherentPurity.Adaptive.np_double_factory
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:29:57.270802+00:00
-- url     : https://prove2.me/submissions/e35d25d1-8d9c-4625-bab4-11913ea451ae

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace NPDRed

/-- weight of a flip sequence under a `p`-coin -/
def wt (p : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ := ∏ i, (if x i then p else 1 - p)

/-- expectation of a function of the first `n` flips -/
def E (p : ℝ) (n : ℕ) (φ : (Fin n → Bool) → ℝ) : ℝ := ∑ x, wt p x * φ x

/-- Pathwise sandwich: lower/upper conditional output probabilities. -/
structure PathSandwich (a b : ℝ) (f : ℝ → ℝ) where
  L : (n : ℕ) → (Fin n → Bool) → ℝ
  M : (n : ℕ) → (Fin n → Bool) → ℝ
  C : ℝ
  L_nonneg : ∀ n x, 0 ≤ L n x
  L_le_M : ∀ n x, L n x ≤ M n x
  M_le_one : ∀ n x, M n x ≤ 1
  L_mono : ∀ n (x : Fin (n+1) → Bool), L n (Fin.init x) ≤ L (n+1) x
  M_anti : ∀ n (x : Fin (n+1) → Bool), M (n+1) x ≤ M n (Fin.init x)
  low : ∀ p ∈ Set.Icc a b, ∀ n, E p n (L n) ≤ f p
  upp : ∀ p ∈ Set.Icc a b, ∀ n, f p ≤ E p n (M n)
  summ : ∀ p ∈ Set.Icc a b, ∀ N,
    ∑ n ∈ Finset.range N, E p n (fun x => M n x - L n x) ≤ C

variable {a b : ℝ} {f : ℝ → ℝ}

def pre {n : ℕ} (x : Fin n → Bool) (j : ℕ) (hj : j ≤ n) : Fin j → Bool :=
  fun i => x ⟨i, lt_of_lt_of_le i.isLt hj⟩

lemma pre_init {n : ℕ} (x : Fin n → Bool) (j : ℕ) (hj : j + 1 ≤ n) :
    Fin.init (pre x (j+1) hj) = pre x j (by omega) := rfl

lemma pre_self {n : ℕ} (x : Fin n → Bool) : pre x n le_rfl = x := rfl

lemma chain (S : PathSandwich a b f) {n : ℕ} (x : Fin n → Bool) :
    ∀ k (hk : k ≤ n) j (hj : j ≤ k),
      S.L j (pre x j (hj.trans hk)) ≤ S.L k (pre x k hk) ∧
      S.M k (pre x k hk) ≤ S.M j (pre x j (hj.trans hk)) := by
  intro k
  induction k with
  | zero => intro hk j hj; obtain rfl : j = 0 := by omega
            exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro hk j hj
    rcases Nat.lt_or_ge j (k+1) with h | h
    · obtain ⟨h1, h2⟩ := ih (by omega) j (by omega)
      have e1 := S.L_mono k (pre x (k+1) hk)
      have e2 := S.M_anti k (pre x (k+1) hk)
      rw [pre_init] at e1 e2
      exact ⟨h1.trans e1, e2.trans h2⟩
    · obtain rfl : j = k + 1 := by omega
      exact ⟨le_rfl, le_rfl⟩

def factory (S : PathSandwich a b f) : CoinFactory where
  Seed := ℝ
  seedMS := inferInstance
  seedLaw := volume.restrict (Set.Ico (0:ℝ) 1)
  seed_probability := ⟨by simp⟩
  decision n h := if h.1 < S.L n h.2 then Sum.inr true
    else if S.M n h.2 ≤ h.1 then Sum.inr false else Sum.inl ()
  measurable_decision n := by
    refine measurable_from_prod_countable_left fun x => ?_
    exact Measurable.ite (measurableSet_Iio (a := S.L n x)) measurable_const
      (Measurable.ite (measurableSet_Ici (a := S.M n x)) measurable_const measurable_const)

lemma dec_inl (S : PathSandwich a b f) (n : ℕ) (u : ℝ) (x : Fin n → Bool) :
    (factory S).decision n (u, x) = Sum.inl () ↔ S.L n x ≤ u ∧ u < S.M n x := by
  simp only [factory]
  split_ifs with h1 h2 <;> simp_all

lemma undecided_iff (S : PathSandwich a b f) (m : ℕ) (u : ℝ) (x : Fin (m+1) → Bool) :
    (∀ j (hj : j < m + 1), (factory S).decision j (u, fun i => x ⟨i, lt_trans i.isLt hj⟩)
      = Sum.inl ()) ↔ S.L m (Fin.init x) ≤ u ∧ u < S.M m (Fin.init x) := by
  constructor
  · intro h
    exact (dec_inl S m u _).1 (h m (by omega))
  · rintro ⟨h1, h2⟩ j hj
    rw [dec_inl]
    obtain ⟨c1, c2⟩ := chain S x m (by omega) j (by omega)
    exact ⟨c1.trans h1, h2.trans_le c2⟩

lemma stops_zero_true (S : PathSandwich a b f) (u : ℝ) (x : Fin 0 → Bool) :
    stopsAt (factory S) 0 true (u, x) ↔ u < S.L 0 x := by
  simp only [stopsAt, factory]
  split_ifs with h1 h2 <;> simp_all

lemma stops_zero_false (S : PathSandwich a b f) (u : ℝ) (x : Fin 0 → Bool) :
    stopsAt (factory S) 0 false (u, x) ↔ S.M 0 x ≤ u := by
  simp only [stopsAt, factory]
  have := S.L_le_M 0 x
  split_ifs with h1 h2 <;> simp_all
  linarith

lemma stops_succ_true (S : PathSandwich a b f) (m : ℕ) (u : ℝ) (x : Fin (m+1) → Bool) :
    stopsAt (factory S) (m+1) true (u, x) ↔ S.L m (Fin.init x) ≤ u ∧ u < S.L (m+1) x := by
  unfold stopsAt
  rw [undecided_iff]
  have hd : (factory S).decision (m+1) (u, x) = Sum.inr true ↔ u < S.L (m+1) x := by
    simp only [factory]; split_ifs <;> simp_all
  rw [hd]
  have e1 := S.L_le_M (m+1) x
  have e2 := S.M_anti m x
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩

lemma stops_succ_false (S : PathSandwich a b f) (m : ℕ) (u : ℝ) (x : Fin (m+1) → Bool) :
    stopsAt (factory S) (m+1) false (u, x) ↔ S.M (m+1) x ≤ u ∧ u < S.M m (Fin.init x) := by
  unfold stopsAt
  rw [undecided_iff]
  have e1 := S.L_le_M (m+1) x
  have e3 := S.L_mono m x
  have hd : (factory S).decision (m+1) (u, x) = Sum.inr false ↔ S.M (m+1) x ≤ u := by
    simp only [factory]; split_ifs <;> simp_all; linarith
  rw [hd]
  constructor
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩


instance coinLaw_finite (p : ℝ) : IsFiniteMeasure (coinLaw p) :=
  ⟨by simp [coinLaw]⟩

lemma coinLaw_true (p : ℝ) : coinLaw p {true} = ENNReal.ofReal p := by
  simp [coinLaw]
lemma coinLaw_false (p : ℝ) : coinLaw p {false} = ENNReal.ofReal (1 - p) := by
  simp [coinLaw]

lemma wt_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (x : Fin n → Bool) : 0 ≤ wt p x := by
  unfold wt
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith [hp.1, hp.2]

lemma pi_coin_singleton {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (x : Fin n → Bool) :
    (Measure.pi fun _ : Fin n => coinLaw p) {x} = ENNReal.ofReal (wt p x) := by
  rw [Measure.pi_singleton, wt, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp [coinLaw_true, coinLaw_false]
  · intro i _; split_ifs <;> linarith [hp.1, hp.2]

lemma prod_measure {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (I : (Fin n → Bool) → Set ℝ)
    (hI : ∀ x, MeasurableSet (I x)) :
    ((volume.restrict (Set.Ico (0:ℝ) 1)).prod (Measure.pi fun _ : Fin n => coinLaw p))
      {h | h.1 ∈ I h.2} = ∑ x, ENNReal.ofReal (wt p x) * volume (I x ∩ Set.Ico 0 1) := by
  have hs : MeasurableSet {h : ℝ × (Fin n → Bool) | h.1 ∈ I h.2} := by
    have : {h : ℝ × (Fin n → Bool) | h.1 ∈ I h.2} = ⋃ x, I x ×ˢ {x} := by
      ext ⟨u, y⟩; simp
    rw [this]
    exact MeasurableSet.iUnion fun x => (hI x).prod (measurableSet_singleton x)
  rw [Measure.prod_apply_symm hs, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pi_coin_singleton hp, mul_comm]
  congr 1
  exact Measure.restrict_apply (hI x)

lemma marginal (p : ℝ) (m : ℕ) (φ : (Fin m → Bool) → ℝ) :
    ∑ x : Fin (m+1) → Bool, wt p x * φ (Fin.init x) = E p m φ := by
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  have hw : ∀ (y : Fin m → Bool) (c : Bool),
      wt p (fun i => Fin.snoc (α := fun _ => Bool) y c i) = wt p y * (if c then p else 1 - p) := by
    intro y c
    simp only [wt, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hi : ∀ (y : Fin m → Bool) (c : Bool),
      Fin.init (fun i => Fin.snoc (α := fun _ => Bool) y c i) = y := fun y c => Fin.init_snoc _ _
  simp only [hw, hi, E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

lemma E_zero (p : ℝ) (φ : (Fin 0 → Bool) → ℝ) (x : Fin 0 → Bool) : E p 0 φ = φ x := by
  simp [E, wt, Subsingleton.elim _ x]


lemma stopMass_eq (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (c : Bool)
    (I : (Fin n → Bool) → Set ℝ) (hI : ∀ x, MeasurableSet (I x))
    (hiff : ∀ u x, stopsAt (factory S) n c (u, x) ↔ u ∈ I x) :
    stopMass (factory S) p n c = ∑ x, ENNReal.ofReal (wt p x) * volume (I x ∩ Set.Ico 0 1) := by
  rw [← prod_measure hp I hI]
  unfold stopMass
  congr 1
  ext ⟨u, x⟩
  exact hiff u x

lemma vol_Ico {α β : ℝ} (h0 : 0 ≤ α) (h1 : β ≤ 1) :
    volume (Set.Ico α β ∩ Set.Ico 0 1) = ENNReal.ofReal (β - α) := by
  rw [Set.inter_eq_left.2]
  · simp
  · intro u hu; exact ⟨h0.trans hu.1, hu.2.trans_le h1⟩

lemma sum_ofReal {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (d : (Fin n → Bool) → ℝ)
    (hd : ∀ x, 0 ≤ d x) :
    ∑ x, ENNReal.ofReal (wt p x) * ENNReal.ofReal (d x) = ENNReal.ofReal (E p n d) := by
  rw [E, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (wt_nonneg hp x)).symm
  · intro x _; exact mul_nonneg (wt_nonneg hp x) (hd x)

/-- real stopping masses -/
def dT (S : PathSandwich a b f) (p : ℝ) : ℕ → ℝ
  | 0 => E p 0 (S.L 0)
  | m+1 => E p (m+1) (S.L (m+1)) - E p m (S.L m)
def dF (S : PathSandwich a b f) (p : ℝ) : ℕ → ℝ
  | 0 => 1 - E p 0 (S.M 0)
  | m+1 => E p m (S.M m) - E p (m+1) (S.M (m+1))

lemma stopMass_true (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    stopMass (factory S) p n true = ENNReal.ofReal (dT S p n) := by
  cases n with
  | zero =>
    rw [stopMass_eq S hp 0 true (fun x => Set.Iio (S.L 0 x)) (fun _ => measurableSet_Iio)]
    · simp only [dT]
      rw [← sum_ofReal hp _ (S.L_nonneg 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Set.inter_comm, Set.Ico_inter_Iio, min_eq_right
        ((S.L_le_M 0 x).trans (S.M_le_one 0 x)), Real.volume_Ico, sub_zero]
    · intro u x
      exact stops_zero_true S u x
  | succ m =>
    rw [stopMass_eq S hp (m+1) true (fun x => Set.Ico (S.L m (Fin.init x)) (S.L (m+1) x))
      (fun _ => measurableSet_Ico)]
    · simp only [dT]
      rw [← marginal p m (S.L m)]
      have : E p (m+1) (S.L (m+1)) - ∑ x : Fin (m+1) → Bool, wt p x * S.L m (Fin.init x)
          = E p (m+1) (fun x => S.L (m+1) x - S.L m (Fin.init x)) := by
        simp [E, mul_sub, Finset.sum_sub_distrib]
      rw [this, ← sum_ofReal hp _ (fun x => sub_nonneg.2 (S.L_mono m x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [vol_Ico (S.L_nonneg _ _) ((S.L_le_M _ x).trans (S.M_le_one _ x))]
    · intro u x
      exact stops_succ_true S m u x


lemma stopMass_false (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    stopMass (factory S) p n false = ENNReal.ofReal (dF S p n) := by
  cases n with
  | zero =>
    rw [stopMass_eq S hp 0 false (fun x => Set.Ici (S.M 0 x)) (fun _ => measurableSet_Ici)]
    · simp only [dF]
      have hE : 1 - E p 0 (S.M 0) = E p 0 (fun x => 1 - S.M 0 x) := by simp [E, wt]
      rw [hE, ← sum_ofReal hp _ (fun x => sub_nonneg.2 (S.M_le_one 0 x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : Set.Ici (S.M 0 x) ∩ Set.Ico 0 1 = Set.Ico (S.M 0 x) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
        have := (S.L_nonneg 0 x).trans (S.L_le_M 0 x)
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
      rw [hx, Real.volume_Ico]
    · intro u x
      exact stops_zero_false S u x
  | succ m =>
    rw [stopMass_eq S hp (m+1) false (fun x => Set.Ico (S.M (m+1) x) (S.M m (Fin.init x)))
      (fun _ => measurableSet_Ico)]
    · simp only [dF]
      rw [← marginal p m (S.M m)]
      have : ∑ x : Fin (m+1) → Bool, wt p x * S.M m (Fin.init x) - E p (m+1) (S.M (m+1))
          = E p (m+1) (fun x => S.M m (Fin.init x) - S.M (m+1) x) := by
        simp [E, mul_sub, Finset.sum_sub_distrib]
      rw [this, ← sum_ofReal hp _ (fun x => sub_nonneg.2 (S.M_anti m x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [vol_Ico ((S.L_nonneg _ _).trans (S.L_le_M _ x)) (S.M_le_one _ _)]
    · intro u x
      exact stops_succ_false S m u x

lemma E_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} {φ : (Fin n → Bool) → ℝ}
    (h : ∀ x, 0 ≤ φ x) : 0 ≤ E p n φ :=
  Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp x) (h x)

lemma E_sub (p : ℝ) (n : ℕ) (φ ψ : (Fin n → Bool) → ℝ) :
    E p n (fun x => φ x - ψ x) = E p n φ - E p n ψ := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

lemma dT_nonneg (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ dT S p n := by
  cases n with
  | zero => exact E_nonneg hp (S.L_nonneg 0)
  | succ m =>
    simp only [dT]
    rw [← marginal p m (S.L m)]
    have : E p (m+1) (S.L (m+1)) - ∑ x : Fin (m+1) → Bool, wt p x * S.L m (Fin.init x)
        = E p (m+1) (fun x => S.L (m+1) x - S.L m (Fin.init x)) := by
      simp [E, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    exact E_nonneg hp fun x => sub_nonneg.2 (S.L_mono m x)

lemma dF_nonneg (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ dF S p n := by
  cases n with
  | zero =>
    simp only [dF]
    have hE : 1 - E p 0 (S.M 0) = E p 0 (fun x => 1 - S.M 0 x) := by simp [E, wt]
    rw [hE]; exact E_nonneg hp fun x => sub_nonneg.2 (S.M_le_one 0 x)
  | succ m =>
    simp only [dF]
    rw [← marginal p m (S.M m)]
    have : ∑ x : Fin (m+1) → Bool, wt p x * S.M m (Fin.init x) - E p (m+1) (S.M (m+1))
        = E p (m+1) (fun x => S.M m (Fin.init x) - S.M (m+1) x) := by
      simp [E, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    exact E_nonneg hp fun x => sub_nonneg.2 (S.M_anti m x)

lemma sum_dT (S : PathSandwich a b f) (p : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), dT S p n = E p N (S.L N) := by
  induction N with
  | zero => simp [dT]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [dT]; ring

lemma sum_dTF (S : PathSandwich a b f) (p : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), (dF S p n + dT S p n) = 1 - E p N (fun x => S.M N x - S.L N x) := by
  rw [E_sub]
  induction N with
  | zero => simp [dT, dF]; ring
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [dT, dF]; ring

lemma sum_cost (S : PathSandwich a b f) (p : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), (n:ℝ) * (dF S p n + dT S p n) =
      ∑ n ∈ Finset.range N, E p n (fun x => S.M n x - S.L n x)
        - N * E p N (fun x => S.M N x - S.L N x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [dT, dF, E_sub]
    push_cast; ring

theorem factory_spec (S : PathSandwich a b f) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∀ p ∈ Set.Icc a b, factoryTerminates (factory S) p ∧
      factoryTrue (factory S) p = ENNReal.ofReal (f p) ∧
      factoryCost (factory S) p ≤ ENNReal.ofReal S.C := by
  intro p hpab
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨ha0.trans hpab.1, hpab.2.trans hb1⟩
  set G : ℕ → ℝ := fun n => E p n (fun x => S.M n x - S.L n x) with hG
  have hG0 : ∀ n, 0 ≤ G n := fun n => E_nonneg hp fun x => sub_nonneg.2 (S.L_le_M n x)
  have hGs : Summable G := summable_of_sum_range_le hG0 (S.summ p hpab)
  have hGt : Filter.Tendsto G Filter.atTop (nhds 0) := hGs.tendsto_atTop_zero
  have hC0 : 0 ≤ S.C := (hG0 0).trans (by simpa using S.summ p hpab 1)
  have hℓ : Filter.Tendsto (fun N => E p N (S.L N)) Filter.atTop (nhds (f p)) := by
    have h1 : Filter.Tendsto (fun N => f p - G N) Filter.atTop (nhds (f p)) := by
      simpa using hGt.const_sub (f p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun N => ?_)
      (fun N => S.low p hpab N)
    have := S.upp p hpab N
    simp only [hG, E_sub]; linarith
  have hsT : HasSum (dT S p) (f p) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (dT_nonneg S hp)]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa only [sum_dT] using hℓ
  have hsTF : HasSum (fun n => dF S p n + dT S p n) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => add_nonneg (dF_nonneg S hp n) (dT_nonneg S hp n))]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp only [sum_dTF]
    simpa using hGt.const_sub 1
  refine ⟨?_, ?_, ?_⟩
  · unfold factoryTerminates
    simp only [stopMass_true S hp, stopMass_false S hp]
    simp_rw [← ENNReal.ofReal_add (dF_nonneg S hp _) (dT_nonneg S hp _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => add_nonneg (dF_nonneg S hp n) (dT_nonneg S hp n))
      hsTF.summable, hsTF.tsum_eq, ENNReal.ofReal_one]
  · unfold factoryTrue
    simp only [stopMass_true S hp]
    rw [← ENNReal.ofReal_tsum_of_nonneg (dT_nonneg S hp) hsT.summable, hsT.tsum_eq]
  · unfold factoryCost
    simp only [stopMass_true S hp, stopMass_false S hp]
    have hnn : ∀ n : ℕ, 0 ≤ (n:ℝ) * (dF S p n + dT S p n) := fun n =>
      mul_nonneg n.cast_nonneg (add_nonneg (dF_nonneg S hp n) (dT_nonneg S hp n))
    have he : ∀ n : ℕ, (n : ℝ≥0∞) * (ENNReal.ofReal (dF S p n) + ENNReal.ofReal (dT S p n))
        = ENNReal.ofReal ((n:ℝ) * (dF S p n + dT S p n)) := by
      intro n
      rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (dF_nonneg S hp _) (dT_nonneg S hp _)]
    simp_rw [he]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn n)]
    refine ENNReal.ofReal_le_ofReal ?_
    cases N with
    | zero => simpa using hC0
    | succ K =>
      rw [sum_cost]
      have := S.summ p hpab K
      have := mul_nonneg (K.cast_nonneg : (0:ℝ) ≤ K) (hG0 K)
      simp only [hG] at *
      linarith


/-! ## Bernstein-coefficient sandwiches (Nacu–Peres form) -/

/-- number of heads -/
def cnt {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, (if x i then 1 else 0)

lemma cnt_snoc {n : ℕ} (y : Fin n → Bool) (c : Bool) :
    cnt (Fin.snoc (α := fun _ => Bool) y c) = cnt y + (if c then 1 else 0) := by
  rw [cnt, cnt, Fin.sum_univ_castSucc]
  simp

lemma cnt_le {n : ℕ} (x : Fin n → Bool) : cnt x ≤ n := by
  unfold cnt
  calc ∑ i, (if x i then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = n := by simp

lemma wt_eq (p : ℝ) {n : ℕ} (x : Fin n → Bool) :
    wt p x = p ^ (cnt x) * (1 - p) ^ (n - cnt x) := by
  induction n with
  | zero => simp [wt, cnt]
  | succ n ih =>
    have hx : x = Fin.snoc (α := fun _ => Bool) (Fin.init x) (x (Fin.last n)) :=
      (Fin.snoc_init_self x).symm
    have hw : wt p x = wt p (Fin.init x) * (if x (Fin.last n) then p else 1 - p) := by
      rw [wt, Fin.prod_univ_castSucc]; rfl
    rw [hw, ih, hx, cnt_snoc, ← hx]
    have hc := cnt_le (Fin.init x)
    cases x (Fin.last n)
    · simp only [Bool.false_eq_true, if_false, add_zero]
      rw [show n + 1 - cnt (Fin.init x) = (n - cnt (Fin.init x)) + 1 by omega, pow_succ]; ring
    · simp only [if_true]
      rw [show n + 1 - (cnt (Fin.init x) + 1) = n - cnt (Fin.init x) by omega, pow_succ]; ring

/-- class sum -/
def SC (n : ℕ) (φ : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ := ∑ x, if cnt x = k then φ x else 0

lemma E_eq_SC (p : ℝ) (n : ℕ) (φ : (Fin n → Bool) → ℝ) :
    E p n φ = ∑ k ∈ Finset.range (n+1), p ^ k * (1 - p) ^ (n - k) * SC n φ k := by
  simp only [E, SC, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (cnt x)]
  · simp [wt_eq]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (cnt_le x))) h

lemma SC_succ (n : ℕ) (φ : (Fin (n+1) → Bool) → ℝ) (k : ℕ) :
    SC (n+1) φ k = (∑ y : Fin n → Bool,
        if cnt y + 1 = k then φ (Fin.snoc (α := fun _ => Bool) y true) else 0) +
      ∑ y : Fin n → Bool, if cnt y = k then φ (Fin.snoc (α := fun _ => Bool) y false) else 0 := by
  rw [SC, ← (Fin.snocEquiv (fun _ => Bool)).sum_comp]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ => ?_ <;> simp [cnt_snoc]

lemma SC_shift (n : ℕ) (φ : (Fin n → Bool) → ℝ) (k : ℕ) :
    (∑ y : Fin n → Bool, if cnt y + 1 = k then φ y else 0) =
      if k = 0 then 0 else SC n φ (k - 1) := by
  split_ifs with hk
  · subst hk; simp
  · simp only [SC]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1; apply propext; omega


/-- Bernstein polynomial with coefficients `c` of degree `n` at `p`. -/
def bern (n : ℕ) (c : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), c k * (n.choose k) * p ^ k * (1 - p) ^ (n - k)

/-- Nacu–Peres-type sandwich: Bernstein coefficients `A n k ≤ B n k` of lower/upper
polynomials of degree `n`, consistent under degree elevation `n → n+1`. -/
structure CoeffSandwich (a b : ℝ) (f : ℝ → ℝ) where
  A : ℕ → ℕ → ℝ
  B : ℕ → ℕ → ℝ
  C : ℝ
  A_nonneg : ∀ n k, 0 ≤ A n k
  A_le_B : ∀ n k, A n k ≤ B n k
  B_le_one : ∀ n k, B n k ≤ 1
  A_cons : ∀ n k : ℕ, k ≤ n + 1 →
    (k:ℝ) * A n (k-1) + ((n+1-k : ℕ):ℝ) * A n k ≤ ((n:ℝ)+1) * A (n+1) k
  B_cons : ∀ n k : ℕ, k ≤ n + 1 →
    ((n:ℝ)+1) * B (n+1) k ≤ (k:ℝ) * B n (k-1) + ((n+1-k : ℕ):ℝ) * B n k
  low : ∀ p ∈ Set.Icc a b, ∀ n, bern n (A n) p ≤ f p
  upp : ∀ p ∈ Set.Icc a b, ∀ n, f p ≤ bern n (B n) p
  summ : ∀ p ∈ Set.Icc a b, ∀ N,
    ∑ n ∈ Finset.range N, (bern n (B n) p - bern n (A n) p) ≤ C

/-- degree elevation average -/
def elev (c : ℕ → ℝ) (n k : ℕ) : ℝ := ((k:ℝ) * c (k-1) + ((n+1-k : ℕ):ℝ) * c k) / ((n:ℝ)+1)

def rr (T : CoeffSandwich a b f) (n k : ℕ) : ℝ :=
  if elev (T.B n) n k = elev (T.A n) n k then 0
  else (T.A (n+1) k - elev (T.A n) n k) / (elev (T.B n) n k - elev (T.A n) n k)
def ss (T : CoeffSandwich a b f) (n k : ℕ) : ℝ :=
  if elev (T.B n) n k = elev (T.A n) n k then 0
  else (elev (T.B n) n k - T.B (n+1) k) / (elev (T.B n) n k - elev (T.A n) n k)

def LM (T : CoeffSandwich a b f) : (n : ℕ) → (Fin n → Bool) → ℝ × ℝ
  | 0, _ => (T.A 0 0, T.B 0 0)
  | n+1, x =>
    let q := LM T n (Fin.init x)
    (q.1 + rr T n (cnt x) * (q.2 - q.1), q.2 - ss T n (cnt x) * (q.2 - q.1))

lemma elev_le (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    elev (T.A n) n k ≤ T.A (n+1) k ∧ T.A (n+1) k ≤ T.B (n+1) k ∧
      T.B (n+1) k ≤ elev (T.B n) n k := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  refine ⟨?_, T.A_le_B _ _, ?_⟩
  · rw [elev, div_le_iff₀ hn]; linarith [T.A_cons n k hk]
  · rw [elev, le_div_iff₀ hn]; linarith [T.B_cons n k hk]

lemma rr_ss (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    0 ≤ rr T n k ∧ 0 ≤ ss T n k ∧ rr T n k + ss T n k ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := elev_le T n k hk
  unfold rr ss
  split_ifs with h
  · simp
  · have hpos : 0 < elev (T.B n) n k - elev (T.A n) n k := by
      rcases (show elev (T.A n) n k ≤ elev (T.B n) n k by linarith).lt_or_eq with h' | h'
      · linarith
      · exact absurd h'.symm h
    refine ⟨div_nonneg (by linarith) hpos.le, div_nonneg (by linarith) hpos.le, ?_⟩
    rw [← add_div, div_le_one hpos]; linarith

lemma LM_bounds (T : CoeffSandwich a b f) (n : ℕ) (x : Fin n → Bool) :
    0 ≤ (LM T n x).1 ∧ (LM T n x).1 ≤ (LM T n x).2 ∧ (LM T n x).2 ≤ 1 := by
  induction n with
  | zero => exact ⟨T.A_nonneg 0 0, T.A_le_B 0 0, T.B_le_one 0 0⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Fin.init x)
    obtain ⟨r0, s0, rs⟩ := rr_ss T n (cnt x) (cnt_le x)
    simp only [LM]
    set L := (LM T n (Fin.init x)).1
    set M := (LM T n (Fin.init x)).2
    have hg : 0 ≤ M - L := by linarith
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩


lemma rr_eq (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    elev (T.A n) n k + rr T n k * (elev (T.B n) n k - elev (T.A n) n k) = T.A (n+1) k := by
  obtain ⟨h1, h2, h3⟩ := elev_le T n k hk
  unfold rr
  split_ifs with h
  · rw [h] at h3; linarith
  · have : elev (T.B n) n k - elev (T.A n) n k ≠ 0 := sub_ne_zero.2 h
    field_simp; ring

lemma ss_eq (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    elev (T.B n) n k - ss T n k * (elev (T.B n) n k - elev (T.A n) n k) = T.B (n+1) k := by
  obtain ⟨h1, h2, h3⟩ := elev_le T n k hk
  unfold ss
  split_ifs with h
  · rw [h] at h3 ⊢; linarith
  · have : elev (T.B n) n k - elev (T.A n) n k ≠ 0 := sub_ne_zero.2 h
    field_simp; ring

lemma PA (c : ℕ → ℝ) (n k : ℕ) :
    (if k = 0 then 0 else ((n.choose (k-1) : ℕ) : ℝ) * c (k-1)) + ((n.choose k : ℕ) : ℝ) * c k
      = (((n+1).choose k : ℕ) : ℝ) * elev c n k := by
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  unfold elev
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; field_simp
  · rw [if_neg hk.ne']
    have e1 : ((n + 1 : ℕ) : ℝ) * (n.choose (k-1) : ℕ) = (((n+1).choose k : ℕ) : ℝ) * k := by
      have := Nat.add_one_mul_choose_eq n (k-1)
      rw [Nat.sub_add_cancel hk] at this
      exact_mod_cast this
    have e2 : ((n.choose k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)
        = (((n+1).choose k : ℕ) : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    push_cast at e1 e2
    field_simp
    linear_combination c (k-1) * e1 + c k * e2

lemma split_ite (P : Prop) [Decidable P] (α β L M : ℝ) :
    (if P then α * L + β * M else 0) = α * (if P then L else 0) + β * (if P then M else 0) := by
  split_ifs <;> ring

lemma LM_class (T : CoeffSandwich a b f) (n : ℕ) : ∀ k,
    SC n (fun x => (LM T n x).1) k = ((n.choose k : ℕ) : ℝ) * T.A n k ∧
    SC n (fun x => (LM T n x).2) k = ((n.choose k : ℕ) : ℝ) * T.B n k := by
  induction n with
  | zero =>
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [SC, cnt, LM]
    · simp only [SC, cnt, Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_eq_zero_of_lt hk]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, CharP.cast_eq_zero, zero_mul]
      simp
      exact ⟨fun h => (hk.ne h).elim, fun h => (hk.ne h).elim⟩
  | succ n ih =>
    intro k
    have key : ∀ (c : Bool) (y : Fin n → Bool),
        LM T (n+1) (Fin.snoc (α := fun _ => Bool) y c) =
          ((1 - rr T n (cnt y + if c then 1 else 0)) * (LM T n y).1
              + rr T n (cnt y + if c then 1 else 0) * (LM T n y).2,
           ss T n (cnt y + if c then 1 else 0) * (LM T n y).1
              + (1 - ss T n (cnt y + if c then 1 else 0)) * (LM T n y).2) := by
      intro c y
      simp only [LM, Fin.init_snoc, cnt_snoc]
      ext <;> simp only <;> ring
    have S1 : ∀ (sel : ℝ × ℝ → ℝ),
        (∑ y : Fin n → Bool, if cnt y + 1 = k then sel (LM T (n+1)
            (Fin.snoc (α := fun _ => Bool) y true)) else 0) =
        ∑ y : Fin n → Bool, if cnt y + 1 = k then sel
          ((1 - rr T n k) * (LM T n y).1 + rr T n k * (LM T n y).2,
           ss T n k * (LM T n y).1 + (1 - ss T n k) * (LM T n y).2) else 0 := by
      intro sel
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rw [key]; simp only [if_true, h]
      · rfl
    have S0 : ∀ (sel : ℝ × ℝ → ℝ),
        (∑ y : Fin n → Bool, if cnt y = k then sel (LM T (n+1)
            (Fin.snoc (α := fun _ => Bool) y false)) else 0) =
        ∑ y : Fin n → Bool, if cnt y = k then sel
          ((1 - rr T n k) * (LM T n y).1 + rr T n k * (LM T n y).2,
           ss T n k * (LM T n y).1 + (1 - ss T n k) * (LM T n y).2) else 0 := by
      intro sel
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rw [key]; simp only [Bool.false_eq_true, if_false, add_zero, h]
      · rfl
    have hsh : ∀ φ : (Fin n → Bool) → ℝ,
        (∑ y : Fin n → Bool, if cnt y + 1 = k then φ y else 0) =
          if k = 0 then 0 else SC n φ (k - 1) := fun φ => SC_shift n φ k
    have hL1 := hsh (fun y => (LM T n y).1)
    have hM1 := hsh (fun y => (LM T n y).2)
    have hL0 : SC n (fun y => (LM T n y).1) k = _ := (ih k).1
    have hM0 : SC n (fun y => (LM T n y).2) k = _ := (ih k).2
    have hPA := PA (T.A n) n k
    have hPB := PA (T.B n) n k
    have hL1' : (if k = 0 then 0 else SC n (fun y => (LM T n y).1) (k - 1))
        = (if k = 0 then 0 else ((n.choose (k-1) : ℕ) : ℝ) * T.A n (k-1)) := by
      split_ifs
      · rfl
      · exact (ih (k-1)).1
    have hM1' : (if k = 0 then 0 else SC n (fun y => (LM T n y).2) (k - 1))
        = (if k = 0 then 0 else ((n.choose (k-1) : ℕ) : ℝ) * T.B n (k-1)) := by
      split_ifs
      · rfl
      · exact (ih (k-1)).2
    have eL : (∑ i : Fin n → Bool, if cnt i = k then (LM T n i).1 else 0)
        = ((n.choose k : ℕ) : ℝ) * T.A n k := (ih k).1
    have eM : (∑ i : Fin n → Bool, if cnt i = k then (LM T n i).2 else 0)
        = ((n.choose k : ℕ) : ℝ) * T.B n k := (ih k).2
    constructor
    · rw [SC_succ, S1 Prod.fst, S0 Prod.fst]
      simp only [split_ite, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL1, hM1, hL1', hM1', eL, eM]
      rcases le_or_gt k (n+1) with hk | hk
      · rw [← rr_eq T n k hk]
        linear_combination (1 - rr T n k) * hPA + rr T n k * hPB
      · have hC : (((n+1).choose k : ℕ) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt hk]; simp
        linear_combination (1 - rr T n k) * hPA + rr T n k * hPB +
          ((1 - rr T n k) * elev (T.A n) n k + rr T n k * elev (T.B n) n k - T.A (n+1) k) * hC
    · rw [SC_succ, S1 Prod.snd, S0 Prod.snd]
      simp only [split_ite, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL1, hM1, hL1', hM1', eL, eM]
      rcases le_or_gt k (n+1) with hk | hk
      · rw [← ss_eq T n k hk]
        linear_combination ss T n k * hPA + (1 - ss T n k) * hPB
      · have hC : (((n+1).choose k : ℕ) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt hk]; simp
        linear_combination ss T n k * hPA + (1 - ss T n k) * hPB +
          (ss T n k * elev (T.A n) n k + (1 - ss T n k) * elev (T.B n) n k - T.B (n+1) k) * hC


lemma E_LM (T : CoeffSandwich a b f) (p : ℝ) (n : ℕ) :
    E p n (fun x => (LM T n x).1) = bern n (T.A n) p ∧
    E p n (fun x => (LM T n x).2) = bern n (T.B n) p := by
  constructor <;>
  · rw [E_eq_SC, bern]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [(LM_class T n k).1, (LM_class T n k).2]
    ring

def toPath (T : CoeffSandwich a b f) : PathSandwich a b f where
  L n x := (LM T n x).1
  M n x := (LM T n x).2
  C := T.C
  L_nonneg n x := (LM_bounds T n x).1
  L_le_M n x := (LM_bounds T n x).2.1
  M_le_one n x := (LM_bounds T n x).2.2
  L_mono n x := by
    obtain ⟨h1, h2, h3⟩ := LM_bounds T n (Fin.init x)
    obtain ⟨r0, s0, rs⟩ := rr_ss T n (cnt x) (cnt_le x)
    simp only [LM]
    nlinarith
  M_anti n x := by
    obtain ⟨h1, h2, h3⟩ := LM_bounds T n (Fin.init x)
    obtain ⟨r0, s0, rs⟩ := rr_ss T n (cnt x) (cnt_le x)
    simp only [LM]
    nlinarith
  low p hp n := by rw [(E_LM T p n).1]; exact T.low p hp n
  upp p hp n := by rw [(E_LM T p n).2]; exact T.upp p hp n
  summ p hp N := by
    simp_rw [E_sub, (E_LM T p _).1, (E_LM T p _).2]
    exact T.summ p hp N

/-- **Reduction (Nacu–Peres, Theorem 1 direction "sandwich ⇒ simulation")**: a consistent
Bernstein sandwich with summable gaps yields a Bernoulli factory with bounded expected cost. -/
theorem factory_of_coeffSandwich (T : CoeffSandwich a b f) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∃ (F : CoinFactory) (Cf : ℝ), 0 < Cf ∧ ∀ p ∈ Set.Icc a b,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
      factoryCost F p ≤ ENNReal.ofReal Cf := by
  refine ⟨factory (toPath T), max T.C 1, lt_max_of_lt_right one_pos, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := factory_spec (toPath T) ha0 hb1 p hp
  exact ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

end NPDRed

namespace NPDB
open NPDRed

lemma bern_elev (c : ℕ → ℝ) (m : ℕ) (p : ℝ) : bern (m+1) (elev c m) p = bern m c p := by
  have h1 : ∀ k ∈ Finset.range (m+1+1), elev c m k * ((m+1).choose k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k)
      = (if k = 0 then 0 else ((m.choose (k-1) : ℕ) : ℝ) * c (k-1)) * p ^ k * (1 - p) ^ (m + 1 - k)
        + ((m.choose k : ℕ) : ℝ) * c k * p ^ k * (1 - p) ^ (m + 1 - k) := by
    intro k _
    have := PA c m k
    linear_combination (-(p ^ k * (1 - p) ^ (m + 1 - k))) * this
  unfold bern
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_range_succ' _ (m+1),
    Finset.sum_range_succ _ (m+1)]
  simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, Nat.choose_succ_self,
    Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_add_right]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have : m + 1 - k = m - k + 1 := by omega
  rw [this]
  ring

lemma bern_congr {m : ℕ} {c c' : ℕ → ℝ} (h : ∀ i ≤ m, c i = c' i) (p : ℝ) :
    bern m c p = bern m c' p := by
  unfold bern
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

lemma bern_mono {m : ℕ} {c c' : ℕ → ℝ} (h : ∀ i ≤ m, c i ≤ c' i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bern m c p ≤ bern m c' p := by
  unfold bern
  apply Finset.sum_le_sum
  intro i hi
  have h1p : 0 ≤ 1 - p := by linarith
  have hX : 0 ≤ (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i) := by positivity
  have := mul_le_mul_of_nonneg_right (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) hX
  calc c i * (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)
      = c i * ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) := by ring
    _ ≤ c' i * ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) := this
    _ = _ := by ring

lemma npdb_eval (m k : ℕ) (p : ℝ) :
    (bernsteinPolynomial ℝ m k).eval p = (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by
  simp [bernsteinPolynomial]

lemma npdb_bern_eq (m : ℕ) (c : ℕ → ℝ) (p : ℝ) :
    bern m c p = ∑ k ∈ Finset.range (m+1), c k * (bernsteinPolynomial ℝ m k).eval p := by
  unfold bern
  apply Finset.sum_congr rfl
  intro k _
  rw [npdb_eval]; ring

lemma npdb_E0 (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m+1), (bernsteinPolynomial ℝ m k).eval p = 1 := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ m)
  simpa [Polynomial.eval_finsetSum] using this

lemma npdb_E1 (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m+1), (k:ℝ) * (bernsteinPolynomial ℝ m k).eval p = m * p := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ m)
  simpa [Polynomial.eval_finsetSum, nsmul_eq_mul] using this

lemma npdb_E2 (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m+1), ((m:ℝ) * p - k) ^ 2 * (bernsteinPolynomial ℝ m k).eval p
      = m * p * (1 - p) := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ m)
  simpa [Polynomial.eval_finsetSum, nsmul_eq_mul] using this

lemma npdb_bern_smul (m : ℕ) (a : ℝ) (c : ℕ → ℝ) (p : ℝ) :
    bern m (fun i => a * c i) p = a * bern m c p := by
  unfold bern
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

lemma npdb_bern_sub (m : ℕ) (c c' : ℕ → ℝ) (p : ℝ) :
    bern m (fun i => c i - c' i) p = bern m c p - bern m c' p := by
  unfold bern
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros; ring

lemma bern_const (m : ℕ) (a p : ℝ) : bern m (fun _ => a) p = a := by
  rw [npdb_bern_eq, ← Finset.mul_sum, npdb_E0, mul_one]

lemma bern_lin {m : ℕ} (hm : 1 ≤ m) (a b p : ℝ) :
    bern m (fun i => a + b * ((i:ℝ) / m)) p = a + b * p := by
  have hm0 : (m:ℝ) ≠ 0 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    positivity
  rw [npdb_bern_eq]
  have : ∀ k ∈ Finset.range (m+1), (a + b * ((k:ℝ) / m)) * (bernsteinPolynomial ℝ m k).eval p
      = a * (bernsteinPolynomial ℝ m k).eval p
        + (b / m) * ((k:ℝ) * (bernsteinPolynomial ℝ m k).eval p) := by
    intros; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    npdb_E0, npdb_E1]
  field_simp

lemma npdb_var_eq {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    bern m (fun i => ((i:ℝ) / m - p) ^ 2) p = p * (1 - p) / m := by
  have hm0 : (m:ℝ) ≠ 0 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    positivity
  rw [npdb_bern_eq]
  have : ∀ k ∈ Finset.range (m+1), (((k:ℝ) / m - p) ^ 2) * (bernsteinPolynomial ℝ m k).eval p
      = (1 / (m:ℝ) ^ 2) * (((m:ℝ) * p - k) ^ 2 * (bernsteinPolynomial ℝ m k).eval p) := by
    intros; field_simp; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, npdb_E2]
  field_simp

lemma bern_var {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bern m (fun i => ((i:ℝ) / m - p) ^ 2) p ≤ 1 / (4 * m) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [npdb_var_eq hm, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [sq_nonneg (p - 1/2)]

lemma bern_r1 {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/2 - 4*ε) :
    bern m (fun i => max 0 ((i:ℝ) / m - (1/2 - 3*ε))) p ≤ 1 / (16 * ε * m) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp1 : p ≤ 1 := by linarith
  have hpt : ∀ i ≤ m, max 0 ((i:ℝ) / m - (1/2 - 3*ε)) ≤ (1 / (4*ε)) * ((i:ℝ) / m - p) ^ 2 := by
    intro i _
    set d := (i:ℝ) / m - p
    have hx : (i:ℝ) / m = d + p := by simp [d]
    rw [hx]
    apply max_le
    · positivity
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (d - 2*ε)]
  calc _ ≤ bern m (fun i => (1 / (4*ε)) * ((i:ℝ) / m - p) ^ 2) p := bern_mono hpt hp0 hp1
    _ = (1 / (4*ε)) * bern m (fun i => ((i:ℝ) / m - p) ^ 2) p := npdb_bern_smul _ _ _ _
    _ ≤ (1 / (4*ε)) * (1 / (4 * m)) := by
        gcongr
        exact bern_var hm hp0 hp1
    _ = 1 / (16 * ε * m) := by field_simp; ring

lemma bern_f_low {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/2 - 4*ε) :
    2 * p - bern m (fun i => min (2 * ((i:ℝ) / m)) (1 - 2*ε)) p ≤ 1 / (ε * m) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp1 : p ≤ 1 := by linarith
  have h2p : 2 * p = bern m (fun i => 0 + 2 * ((i:ℝ) / m)) p := by
    rw [bern_lin hm]; ring
  have hpt : ∀ i ≤ m, (0 + 2 * ((i:ℝ) / m)) - min (2 * ((i:ℝ) / m)) (1 - 2*ε)
      ≤ (1 / (4*ε)) * ((i:ℝ) / m - p) ^ 2 := by
    intro i _
    set d := (i:ℝ) / m - p
    have hx : (i:ℝ) / m = d + p := by simp [d]
    rw [hx, sub_le_comm]
    apply le_min
    · have : 0 ≤ (1 / (4*ε)) * d ^ 2 := by positivity
      linarith
    · have : 2 * (d + p) - (1 - 2*ε) ≤ (1 / (4*ε)) * d ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg (d - 4*ε)]
      linarith
  rw [h2p, ← npdb_bern_sub]
  calc _ ≤ bern m (fun i => (1 / (4*ε)) * ((i:ℝ) / m - p) ^ 2) p := bern_mono hpt hp0 hp1
    _ = (1 / (4*ε)) * bern m (fun i => ((i:ℝ) / m - p) ^ 2) p := npdb_bern_smul _ _ _ _
    _ ≤ (1 / (4*ε)) * (1 / (4 * m)) := by
        gcongr
        exact bern_var hm hp0 hp1
    _ = 1 / (16 * (ε * m)) := by field_simp; ring
    _ ≤ 1 / (ε * m) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_pos hε (show (0:ℝ) < m by linarith)]

end NPDB

namespace NPDE
open NPDRed

lemma elev_mono {c c' : ℕ → ℝ} (h : ∀ i, c i ≤ c' i) (n k : ℕ) : elev c n k ≤ elev c' n k := by
  unfold elev
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := h (k-1); have := h k
  have h1 : (0:ℝ) ≤ k := by positivity
  have h2 : (0:ℝ) ≤ ((n+1-k : ℕ):ℝ) := by positivity
  nlinarith

lemma elev_congr {c c' : ℕ → ℝ} {n : ℕ} (h : ∀ i ≤ n, c i = c' i) {k : ℕ} (hk : k ≤ n + 1) :
    elev c n k = elev c' n k := by
  unfold elev
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [h 0 (Nat.zero_le _)]
  · rw [h (k-1) (by omega)]
    rcases Nat.lt_or_ge k (n+1) with hlt | hge
    · rw [h k (by omega)]
    · have : n + 1 - k = 0 := by omega
      simp [this]

lemma elev_lin2 (c c' : ℕ → ℝ) (a b : ℝ) (n k : ℕ) :
    elev (fun i => a * c i + b * c' i) n k = a * elev c n k + b * elev c' n k := by
  unfold elev; field_simp; ring

lemma elev_const (a : ℝ) {n k : ℕ} (hk : k ≤ n + 1) : elev (fun _ => a) n k = a := by
  unfold elev
  have : ((n+1-k : ℕ):ℝ) = (n:ℝ) + 1 - k := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [this]; field_simp; ring

lemma elev_x {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n + 1) :
    elev (fun i => (i:ℝ) / n) n k = k / ((n:ℝ) + 1) := by
  unfold elev
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : ((n+1-k : ℕ):ℝ) = (n:ℝ) + 1 - k := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [this]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have : ((k-1 : ℕ):ℝ) = (k:ℝ) - 1 := by rw [Nat.cast_sub hk0]; simp
    simp only [this]; field_simp; ring

lemma elev_x2 {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n + 1) :
    elev (fun i => (i:ℝ) * ((i:ℝ) - 1) / ((n:ℝ) * ((n:ℝ) - 1))) n k =
      (k:ℝ) * ((k:ℝ) - 1) / (((n:ℝ) + 1) * n) := by
  unfold elev
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n:ℝ) ≠ 0 := by linarith
  have : ((n+1-k : ℕ):ℝ) = (n:ℝ) + 1 - k := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [this]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have : ((k-1 : ℕ):ℝ) = (k:ℝ) - 1 := by rw [Nat.cast_sub hk0]; simp
    simp only [this]; field_simp; ring

def elevIter (c : ℕ → ℝ) (m : ℕ) : ℕ → ℕ → ℝ
  | 0 => c
  | t+1 => elev (elevIter c m t) (m+t)

lemma iter_mono {c c' : ℕ → ℝ} (h : ∀ i, c i ≤ c' i) (m : ℕ) :
    ∀ t k, elevIter c m t k ≤ elevIter c' m t k := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => intro k; exact elev_mono ih _ _

lemma iter_congr {c c' : ℕ → ℝ} {m : ℕ} (h : ∀ i ≤ m, c i = c' i) :
    ∀ t, ∀ k ≤ m + t, elevIter c m t k = elevIter c' m t k := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => intro k hk; exact elev_congr ih (by omega)

lemma iter_lin2 (c c' : ℕ → ℝ) (a b : ℝ) (m : ℕ) :
    ∀ t k, elevIter (fun i => a * c i + b * c' i) m t k =
      a * elevIter c m t k + b * elevIter c' m t k := by
  intro t
  induction t with
  | zero => intro k; rfl
  | succ t ih =>
    intro k
    simp only [elevIter]
    rw [show elevIter (fun i => a * c i + b * c' i) m t =
      fun i => a * elevIter c m t i + b * elevIter c' m t i from funext ih]
    exact elev_lin2 _ _ _ _ _ _

lemma iter_const (a : ℝ) (m : ℕ) : ∀ t, ∀ k ≤ m + t, elevIter (fun _ => a) m t k = a := by
  intro t
  induction t with
  | zero => intro k _; rfl
  | succ t ih =>
    intro k hk
    simp only [elevIter]
    rw [elev_congr (c' := fun _ => a) ih (by omega), elev_const a (by omega)]

lemma iter_x {m : ℕ} (hm : 1 ≤ m) : ∀ t, ∀ k ≤ m + t,
    elevIter (fun i => (i:ℝ) / m) m t k = k / ((m + t : ℕ) : ℝ) := by
  intro t
  induction t with
  | zero => intro k _; simp [elevIter]
  | succ t ih =>
    intro k hk
    simp only [elevIter]
    rw [elev_congr (c' := fun i => (i:ℝ) / ((m + t : ℕ) : ℝ)) ih (by omega),
      elev_x (by omega) (by omega)]
    push_cast; ring_nf

lemma iter_x2 {m : ℕ} (hm : 2 ≤ m) : ∀ t, ∀ k ≤ m + t,
    elevIter (fun i => (i:ℝ) * ((i:ℝ) - 1) / ((m:ℝ) * ((m:ℝ) - 1))) m t k =
      (k:ℝ) * ((k:ℝ) - 1) / (((m + t : ℕ) : ℝ) * (((m + t : ℕ) : ℝ) - 1)) := by
  intro t
  induction t with
  | zero => intro k _; simp [elevIter]
  | succ t ih =>
    intro k hk
    simp only [elevIter]
    rw [elev_congr (c' := fun i => (i:ℝ) * ((i:ℝ) - 1) / (((m + t : ℕ) : ℝ) * (((m + t : ℕ) : ℝ) - 1)))
      ih (by omega), elev_x2 (by omega) (by omega)]
    push_cast; ring_nf

lemma elev_congr_pre {c c' : ℕ → ℝ} {K : ℕ} (h : ∀ i ≤ K, c i = c' i) {n k : ℕ} (hk : k ≤ K) :
    elev c n k = elev c' n k := by
  unfold elev
  rw [h k hk, h (k-1) (by omega)]

lemma iter_congr_pre {c c' : ℕ → ℝ} {K : ℕ} (h : ∀ i ≤ K, c i = c' i) (m : ℕ) :
    ∀ t, ∀ k ≤ K, elevIter c m t k = elevIter c' m t k := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => intro k hk; exact elev_congr_pre ih hk

lemma iter_aff {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) (t : ℕ) {k : ℕ} (hk : k ≤ m + t) :
    elevIter (fun i => a * ((i:ℝ) / m) + b * 1) m t k = a * (k / ((m + t : ℕ) : ℝ)) + b := by
  rw [iter_lin2, iter_x hm t k hk, iter_const 1 m t k hk, mul_one]

def fK (ε x : ℝ) : ℝ := min (2 * x) (1 - 2 * ε)
def rK (ε x : ℝ) : ℝ := max 0 (x - (1/2 - 3 * ε))

lemma fK_lip (ε a b : ℝ) : fK ε b - fK ε a ≤ 2 * |a - b| := by
  unfold fK
  rcases le_total (2*a) (1 - 2*ε) with h1 | h1 <;> rcases le_total (2*b) (1 - 2*ε) with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    cases abs_cases (a - b) <;> linarith

/-- lower block consistency -/
lemma block_lower (ε : ℝ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {k : ℕ} (hk : k ≤ m + t) :
    elevIter (fun i => fK ε ((i:ℝ) / m)) m t k ≤ fK ε (k / ((m + t : ℕ) : ℝ)) := by
  have h1 : elevIter (fun i => fK ε ((i:ℝ) / m)) m t k ≤
      elevIter (fun i => 2 * ((i:ℝ) / m) + 0 * 1) m t k :=
    iter_mono (fun i => by simp only [fK]; linarith [min_le_left (2 * ((i:ℝ)/m)) (1 - 2*ε)]) m t k
  have h2 : elevIter (fun i => fK ε ((i:ℝ) / m)) m t k ≤
      elevIter (fun i => 0 * ((i:ℝ) / m) + (1 - 2*ε) * 1) m t k :=
    iter_mono (fun i => by simp only [fK]; linarith [min_le_right (2 * ((i:ℝ)/m)) (1 - 2*ε)]) m t k
  rw [iter_aff hm _ _ t hk] at h1 h2
  rw [show fK ε (k / ((m + t : ℕ) : ℝ)) = min (2 * (k / ((m + t : ℕ) : ℝ))) (1 - 2 * ε) from rfl]
  exact le_min (by linarith) (by linarith)

lemma iter_var {m : ℕ} (hm : 2 ≤ m) (t : ℕ) {k : ℕ} (hk : k ≤ m + t) :
    elevIter (fun i => ((i:ℝ) / m - k / ((m + t : ℕ) : ℝ)) ^ 2) m t k ≤
      (t:ℝ) / (4 * m * (((m + t : ℕ) : ℝ) - 1)) := by
  set N : ℝ := ((m + t : ℕ) : ℝ) with hN
  set x : ℝ := k / N with hx
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hN2 : (2:ℝ) ≤ N := by
    have : (0:ℝ) ≤ t := by positivity
    rw [hN]; push_cast; linarith
  have hfun : (fun i : ℕ => ((i:ℝ) / m - x) ^ 2) = fun i : ℕ =>
      ((m:ℝ) - 1) / m * ((i:ℝ) * ((i:ℝ) - 1) / ((m:ℝ) * ((m:ℝ) - 1))) +
      1 * ((1 / m - 2 * x) * ((i:ℝ) / m) + x ^ 2 * 1) := by
    funext i
    have : (m:ℝ) - 1 ≠ 0 := by linarith
    have : (m:ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [hfun, iter_lin2, iter_lin2, iter_x2 hm t k hk, iter_x (by omega) t k hk,
    iter_const 1 m t k hk]
  rw [← hN]
  have hkN : (k:ℝ) ≤ N := by rw [hN]; exact_mod_cast hk
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; exact hkN
  have hV : ((m:ℝ) - 1) / m * ((k:ℝ) * ((k:ℝ) - 1) / (N * (N - 1))) +
      1 * ((1 / m - 2 * x) * (k / N) + x ^ 2 * 1) = x * (1 - x) * (N - m) / (m * (N - 1)) := by
    rw [hx]
    have : N - 1 ≠ 0 := by linarith
    have : N ≠ 0 := by linarith
    have : (m:ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [hV]
  have hNm : N - m = t := by rw [hN]; push_cast; ring
  rw [hNm]
  have hxx : x * (1 - x) ≤ 1/4 := by nlinarith [sq_nonneg (x - 1/2)]
  have hpos : 0 < (m:ℝ) * (N - 1) := by nlinarith
  rw [div_le_div_iff₀ hpos (by nlinarith)]
  have ht : (0:ℝ) ≤ t := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hxx ht]

/-- upper block consistency -/
lemma block_upper {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) {m : ℕ} (hm : 2 ≤ m) (t : ℕ)
    {cA cB η : ℝ} (hcB : 0 ≤ cB) (hcAB : cB ≤ cA) (hη : 0 < η)
    (h1 : (1/2 - 2*ε) * ((m + t : ℕ) : ℝ) ≤ (1/2 - ε) * m)
    (h2 : (t:ℝ) / (4 * m * (((m + t : ℕ) : ℝ) - 1)) / η + η ≤ (cA - cB) * ε)
    {k : ℕ} (hk : k ≤ m + t) :
    fK ε (k / ((m + t : ℕ) : ℝ)) + cB * rK ε (k / ((m + t : ℕ) : ℝ)) ≤
      elevIter (fun i => 1 * fK ε ((i:ℝ) / m) + cA * rK ε ((i:ℝ) / m)) m t k := by
  set N : ℝ := ((m + t : ℕ) : ℝ) with hN
  set x : ℝ := k / N with hx
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hN2 : (2:ℝ) ≤ N := by
    have : (0:ℝ) ≤ t := by positivity
    rw [hN]; push_cast; linarith
  rw [iter_lin2, one_mul]
  -- r part
  have hr : rK ε x ≤ elevIter (fun i => rK ε ((i:ℝ) / m)) m t k := by
    have a1 : elevIter (fun i => 1 * ((i:ℝ) / m) + (-(1/2 - 3*ε)) * 1) m t k ≤
        elevIter (fun i => rK ε ((i:ℝ) / m)) m t k :=
      iter_mono (fun i => by simp only [rK]; linarith [le_max_right 0 ((i:ℝ)/m - (1/2 - 3*ε))]) m t k
    have a2 : elevIter (fun i => 0 * ((i:ℝ) / m) + 0 * 1) m t k ≤
        elevIter (fun i => rK ε ((i:ℝ) / m)) m t k :=
      iter_mono (fun i => by simp only [rK]; linarith [le_max_left 0 ((i:ℝ)/m - (1/2 - 3*ε))]) m t k
    rw [iter_aff (by omega) _ _ t hk] at a1 a2
    rw [← hN, ← hx] at a1 a2
    rw [show rK ε x = max 0 (x - (1/2 - 3*ε)) from rfl]
    exact max_le (by linarith) (by linarith)
  have hr0 : 0 ≤ rK ε x := le_max_left _ _
  by_cases hcase : (k:ℝ) ≤ (1/2 - ε) * m
  · -- f is linear on all relevant indices
    have hloc : ∀ i ≤ k, fK ε ((i:ℝ) / m) = 2 * ((i:ℝ) / m) + 0 * 1 := by
      intro i hi
      have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
      have : 2 * ((i:ℝ) / m) ≤ 1 - 2*ε := by
        rw [div_eq_mul_inv]
        have hminv : (m:ℝ)⁻¹ * m = 1 := inv_mul_cancel₀ (by linarith)
        have : (i:ℝ) * (m:ℝ)⁻¹ ≤ (1/2 - ε) := by
          calc (i:ℝ) * (m:ℝ)⁻¹ ≤ (1/2 - ε) * m * (m:ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (hi'.trans hcase) (by positivity)
            _ = 1/2 - ε := by rw [mul_assoc, mul_inv_cancel₀ (by linarith), mul_one]
        linarith
      simp only [fK, min_eq_left this]; ring
    rw [iter_congr_pre hloc m t k le_rfl, iter_aff (by omega) _ _ t hk]
    have : fK ε x ≤ 2 * x := min_le_left _ _
    rw [← hN, ← hx]
    nlinarith [mul_le_mul_of_nonneg_right hcAB hr0, mul_le_mul_of_nonneg_left hr (hcB.trans hcAB)]
  · push Not at hcase
    -- x is near or above the kink
    have hxk : 1/2 - 2*ε ≤ x := by
      rw [hx, le_div_iff₀ (by linarith)]
      nlinarith
    have hrε : ε ≤ rK ε x := by unfold rK; exact le_max_of_le_right (by linarith)
    -- f part via variance
    have hpt : ∀ i : ℕ, (fK ε x - η) * 1 + (-(1/η)) * (((i:ℝ) / m - x) ^ 2) ≤ fK ε ((i:ℝ) / m) := by
      intro i
      have hl := fK_lip ε ((i:ℝ) / m) x
      have hab : 2 * |(i:ℝ) / m - x| ≤ ((i:ℝ) / m - x) ^ 2 / η + η := by
        have : 0 ≤ (|(i:ℝ) / m - x| - η) ^ 2 := sq_nonneg _
        have hsq : |(i:ℝ) / m - x| ^ 2 = ((i:ℝ) / m - x) ^ 2 := sq_abs _
        rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη]
        nlinarith
      have : (-(1/η)) * (((i:ℝ) / m - x) ^ 2) = -(((i:ℝ) / m - x) ^ 2 / η) := by ring
      rw [this]
      have := abs_sub_comm ((i:ℝ) / m) x
      linarith
    have hf := iter_mono hpt m t k
    rw [iter_lin2, iter_const 1 m t k hk] at hf
    have hV := iter_var hm t hk
    rw [← hN, ← hx] at hV
    have hVη : elevIter (fun i => ((i:ℝ) / m - x) ^ 2) m t k / η ≤
        (t:ℝ) / (4 * m * (N - 1)) / η := div_le_div_of_nonneg_right hV hη.le
    have hf' : fK ε x - η - elevIter (fun i => ((i:ℝ) / m - x) ^ 2) m t k / η ≤
        elevIter (fun i => fK ε ((i:ℝ) / m)) m t k := by
      have : (fK ε x - η) * 1 + -(1/η) * elevIter (fun i => ((i:ℝ) / m - x) ^ 2) m t k =
        fK ε x - η - elevIter (fun i => ((i:ℝ) / m - x) ^ 2) m t k / η := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hr (hcB.trans hcAB),
      mul_le_mul_of_nonneg_left hrε (sub_nonneg.2 hcAB)]

end NPDE

lemma npd_cube_rpow {j n : ℕ} (hj : 1 ≤ j) (hn : n < (j+1)^3) :
    (n:ℝ) ^ (4/3 : ℝ) ≤ 16 * (j:ℝ) ^ 4 := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hn' : (n:ℝ) ≤ 8 * (j:ℝ) ^ 3 := by
    have : (n:ℝ) < ((j:ℝ)+1)^3 := by exact_mod_cast hn
    have h2 : ((j:ℝ)+1)^3 ≤ (2 * (j:ℝ))^3 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    nlinarith
  have hj0 : (0:ℝ) ≤ j := by linarith
  calc (n:ℝ) ^ (4/3 : ℝ) ≤ (8 * (j:ℝ) ^ 3) ^ (4/3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn' (by norm_num)
    _ = 16 * (j:ℝ) ^ 4 := by
        have e8 : (8:ℝ) = 2 ^ (3:ℝ) := by norm_num
        rw [Real.mul_rpow (by norm_num) (by positivity), e8, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (j:ℝ) 3, ← Real.rpow_mul hj0]
        norm_num

lemma npd_summ_rpow (G : ℕ → ℝ) (N0 : ℕ) (M : ℝ) (hM : 0 ≤ M) (h1 : ∀ n, n < N0 → G n ≤ 1)
    (h2 : ∀ n, N0 ≤ n → G n ≤ M * ((n:ℝ) ^ (4/3 : ℝ))⁻¹) (N : ℕ) :
    ∑ n ∈ Finset.range N, G n ≤ (N0:ℝ) + M * ∑' n : ℕ, ((n:ℝ) ^ (4/3 : ℝ))⁻¹ := by
  set t : ℕ → ℝ := fun n => ((n:ℝ) ^ (4/3 : ℝ))⁻¹ with ht
  have ht0 : ∀ n, 0 ≤ t n := fun n => inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hts : Summable t := Real.summable_nat_rpow_inv.2 (by norm_num)
  set ind : ℕ → ℝ := fun n => if n < N0 then 1 else 0 with hind
  have hind0 : ∀ n, 0 ≤ ind n := fun n => by simp only [hind]; split_ifs <;> norm_num
  have hpt : ∀ n, G n ≤ ind n + M * t n := by
    intro n
    have := mul_nonneg hM (ht0 n)
    simp only [hind]
    split_ifs with h
    · linarith [h1 n h]
    · linarith [h2 n (not_lt.1 h)]
  have hI : ∑ n ∈ Finset.range N, ind n ≤ N0 := by
    calc ∑ n ∈ Finset.range N, ind n ≤ ∑ n ∈ Finset.range (N0 + N), ind n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            (fun n _ _ => hind0 n)
      _ = N0 := by
          rw [Finset.sum_range_add]
          have a : ∑ n ∈ Finset.range N0, ind n = N0 := by
            rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun n hn => by
              simp [hind, Finset.mem_range.1 hn])]
            simp
          have b : ∑ i ∈ Finset.range N, ind (N0 + i) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [hind]
          rw [a, b, add_zero]
  calc ∑ n ∈ Finset.range N, G n ≤ ∑ n ∈ Finset.range N, (ind n + M * t n) :=
        Finset.sum_le_sum fun n _ => hpt n
    _ = ∑ n ∈ Finset.range N, ind n + M * ∑ n ∈ Finset.range N, t n := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ N0 + M * ∑' n, t n := by
        gcongr
        exact hts.sum_le_tsum _ fun n _ => ht0 n


namespace NPDM
open NPDRed NPDB NPDE

def cr (n : ℕ) : ℕ := Nat.findGreatest (fun j => j ^ 3 ≤ n) n

lemma cr_le (n : ℕ) : cr n ^ 3 ≤ n :=
  Nat.findGreatest_spec (P := fun j => j ^ 3 ≤ n) (m := 0) (Nat.zero_le n) (by simp)

lemma lt_cr (n : ℕ) : n < (cr n + 1) ^ 3 := by
  by_contra h
  push Not at h
  have hle : cr n + 1 ≤ n := le_trans (Nat.le_self_pow (by norm_num) _) h
  have := Nat.le_findGreatest (P := fun j => j ^ 3 ≤ n) hle h
  unfold cr at this
  omega

lemma cr_eq {j n : ℕ} (h1 : j ^ 3 ≤ n) (h2 : n < (j + 1) ^ 3) : cr n = j := by
  have a : j ≤ cr n := Nat.le_findGreatest (le_trans (Nat.le_self_pow (by norm_num) _) h1) h1
  have b : cr n < j + 1 := by
    by_contra hc
    push Not at hc
    have := Nat.pow_le_pow_left hc 3
    have := cr_le n
    omega
  omega

/-! parameters -/
def JJ (ε : ℝ) : ℕ := ⌈4 / ε ^ 2⌉₊ + 2
def cc (ε : ℝ) (j : ℕ) : ℝ := 6 / ε / j

lemma JJ_ge {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : JJ ε ≤ j) : 4 / ε ^ 2 ≤ j ∧ (2:ℝ) ≤ j := by
  have h1 : (4 / ε ^ 2 : ℝ) ≤ ⌈4 / ε ^ 2⌉₊ := Nat.le_ceil _
  have h2 : ((JJ ε : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
  unfold JJ at h2; push_cast at h2
  have : (0:ℝ) ≤ ⌈4 / ε ^ 2⌉₊ := by positivity
  constructor <;> linarith

lemma P1 {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) {j : ℕ} (hj : JJ ε ≤ j) : cc ε j ≤ 2 * ε := by
  obtain ⟨h1, h2⟩ := JJ_ge hε hj
  unfold cc
  have hj0 : (0:ℝ) < j := by linarith
  rw [div_div, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

lemma P2 {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) {j : ℕ} (hj : JJ ε ≤ j) :
    (1/2 - 2*ε) * (((j ^ 3 + ((j+1) ^ 3 - j ^ 3) : ℕ)) : ℝ) ≤ (1/2 - ε) * ((j ^ 3 : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := JJ_ge hε hj
  have hj3 : j ^ 3 ≤ (j+1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [Nat.add_sub_cancel' hj3]
  push_cast
  rw [div_le_iff₀ (by positivity)] at h1
  have hj0 : (0:ℝ) < j := by linarith
  -- 4 ≤ j ε², so 7/2 j² ≤ ε j³
  have hεj : (4:ℝ) ≤ ε * j := by nlinarith
  nlinarith [mul_pos hj0 hj0]

lemma P3 {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) {j : ℕ} (hj : JJ ε ≤ j) :
    ((((j+1) ^ 3 - j ^ 3 : ℕ)) : ℝ) / (4 * ((j ^ 3 : ℕ) : ℝ) *
      (((j ^ 3 + ((j+1) ^ 3 - j ^ 3) : ℕ) : ℝ) - 1)) / (1 / (j:ℝ) ^ 2) + 1 / (j:ℝ) ^ 2 ≤
      (cc ε j - cc ε (j+1)) * ε := by
  obtain ⟨h1, h2⟩ := JJ_ge hε hj
  have hj3 : j ^ 3 ≤ (j+1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [Nat.add_sub_cancel' hj3, Nat.cast_sub hj3]
  push_cast
  unfold cc
  push_cast
  have hj0 : (0:ℝ) < j := by linarith
  have hD : ((j:ℝ) + 1) ^ 3 - 1 = j^3 + 3*j^2 + 3*j := by ring
  rw [show ((j:ℝ) + 1) ^ 3 - (j:ℝ) ^ 3 = 3 * j^2 + 3 * j + 1 by ring, hD]
  have e : (6 / ε / (j:ℝ) - 6 / ε / ((j:ℝ) + 1)) * ε = 6 / ((j:ℝ) * (j + 1)) := by
    field_simp; ring
  rw [e]
  have hj1 : (1:ℝ) ≤ j := by linarith
  have a : (3 * (j:ℝ)^2 + 3 * j + 1) / (4 * (j:ℝ) ^ 3 * (j^3 + 3*j^2 + 3*j)) / (1 / (j:ℝ) ^ 2)
      ≤ 7 / (4 * (j:ℝ)^2) := by
    set y : ℝ := (j:ℝ) with hy
    have ey : (3 * y^2 + 3 * y + 1) / (4 * y ^ 3 * (y^3 + 3*y^2 + 3*y)) / (1 / y ^ 2) =
        (3 * y^2 + 3 * y + 1) / (4 * y * (y^3 + 3*y^2 + 3*y)) := by
      field_simp
    rw [ey, div_le_div_iff₀ (by positivity) (by positivity)]
    have hT : 3 * y^2 + 3 * y + 1 ≤ 7 * y^2 := by nlinarith
    have hy2 : 0 ≤ y ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hT hy2, pow_pos hj0 3, pow_pos hj0 4, pow_pos hj0 2]
  have b : 3 / (j:ℝ)^2 ≤ 6 / ((j:ℝ) * (j + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have c : 7 / (4 * (j:ℝ)^2) + 1 / (j:ℝ)^2 ≤ 3 / (j:ℝ)^2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hj0 2, pow_pos hj0 4]
  linarith

/-! arrays -/
def αf (ε : ℝ) (j : ℕ) : ℕ → ℝ := fun i => fK ε ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ))
def βf (ε : ℝ) (j : ℕ) : ℕ → ℝ :=
  fun i => 1 * fK ε ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ)) + cc ε j * rK ε ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ))

def AA (ε : ℝ) (n k : ℕ) : ℝ :=
  if n < JJ ε ^ 3 then 0 else
    if k ≤ n then elevIter (αf ε (cr n)) (cr n ^ 3) (n - cr n ^ 3) k else 0
def BB (ε : ℝ) (n k : ℕ) : ℝ :=
  if n < JJ ε ^ 3 then 1 else
    if k ≤ n then elevIter (βf ε (cr n)) (cr n ^ 3) (n - cr n ^ 3) k else 0

lemma cr_ge {ε : ℝ} {n : ℕ} (hn : JJ ε ^ 3 ≤ n) : JJ ε ≤ cr n :=
  Nat.le_findGreatest (le_trans (Nat.le_self_pow (by norm_num) _) hn) hn

lemma cc_nonneg {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 ≤ cc ε j := by unfold cc; positivity

lemma cc_anti {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : 1 ≤ j) : cc ε (j+1) ≤ cc ε j := by
  unfold cc
  have : (1:ℝ) ≤ j := by exact_mod_cast hj
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast; linarith

lemma fK_nonneg {ε : ℝ} (hε8 : ε < 1/8) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fK ε x := by
  unfold fK; exact le_min (by linarith) (by linarith)

lemma rK_nonneg (ε x : ℝ) : 0 ≤ rK ε x := le_max_left _ _

lemma R1 {ε : ℝ} (hε8 : ε < 1/8) (j t : ℕ) {k : ℕ} (hk : k ≤ j ^ 3 + t) :
    0 ≤ elevIter (αf ε j) (j ^ 3) t k := by
  have := iter_mono (c := fun _ => (0:ℝ)) (c' := αf ε j)
    (fun i => fK_nonneg hε8 (by positivity)) (j ^ 3) t k
  rwa [iter_const 0 _ t k hk] at this

lemma R2 {ε : ℝ} (hε : 0 < ε) (j t k : ℕ) :
    elevIter (αf ε j) (j ^ 3) t k ≤ elevIter (βf ε j) (j ^ 3) t k :=
  iter_mono (fun i => by
    simp only [αf, βf, one_mul]
    nlinarith [cc_nonneg hε j, rK_nonneg ε ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ))]) _ t k

lemma R3 {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) {j : ℕ} (hj : JJ ε ≤ j) (t : ℕ) {k : ℕ}
    (hk : k ≤ j ^ 3 + t) : elevIter (βf ε j) (j ^ 3) t k ≤ 1 := by
  have hj1 : 1 ≤ j := by have := (JJ_ge hε hj).2; exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  have hm : (0:ℝ) < ((j ^ 3 : ℕ) : ℝ) := by positivity
  have hle : ∀ i ≤ j ^ 3, βf ε j i = min (βf ε j i) 1 := by
    intro i hi
    symm; apply min_eq_left
    have hx1 : (i:ℝ) / ((j ^ 3 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hm]; exact_mod_cast hi
    have hx0 : (0:ℝ) ≤ (i:ℝ) / ((j ^ 3 : ℕ) : ℝ) := by positivity
    have hf : fK ε ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ)) ≤ 1 - 2 * ε := min_le_right _ _
    have hr : rK ε ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ)) ≤ 1 := max_le (by norm_num) (by linarith)
    have hc := P1 hε hε8 hj
    have hc0 := cc_nonneg hε j
    simp only [βf, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hr hc0]
  rw [iter_congr hle t k hk]
  have := iter_mono (c := fun i => min (βf ε j i) 1) (c' := fun _ => (1:ℝ))
    (fun i => min_le_right _ _) (j ^ 3) t k
  rwa [iter_const 1 _ t k hk] at this

lemma bern_iter (c : ℕ → ℝ) (m : ℕ) (p : ℝ) : ∀ t, bern (m + t) (elevIter c m t) p = bern m c p := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [show m + (t+1) = (m+t)+1 from rfl]; simp only [elevIter]; rw [bern_elev, ih]

lemma AA_eq {ε : ℝ} {n k : ℕ} (hn : JJ ε ^ 3 ≤ n) (hk : k ≤ n) :
    AA ε n k = elevIter (αf ε (cr n)) (cr n ^ 3) (n - cr n ^ 3) k := by
  unfold AA; rw [if_neg (by omega), if_pos hk]
lemma BB_eq {ε : ℝ} {n k : ℕ} (hn : JJ ε ^ 3 ≤ n) (hk : k ≤ n) :
    BB ε n k = elevIter (βf ε (cr n)) (cr n ^ 3) (n - cr n ^ 3) k := by
  unfold BB; rw [if_neg (by omega), if_pos hk]
lemma AA_small {ε : ℝ} {n : ℕ} (hn : n < JJ ε ^ 3) (k : ℕ) : AA ε n k = 0 := by
  unfold AA; rw [if_pos hn]
lemma BB_small {ε : ℝ} {n : ℕ} (hn : n < JJ ε ^ 3) (k : ℕ) : BB ε n k = 1 := by
  unfold BB; rw [if_pos hn]

/-- the step structure of the block index -/
lemma cr_step (n : ℕ) : cr (n+1) = cr n ∨ (cr (n+1) = cr n + 1 ∧ n + 1 = (cr n + 1) ^ 3) := by
  have h1 := cr_le n
  have h2 := lt_cr n
  rcases Nat.lt_or_ge (n+1) ((cr n + 1) ^ 3) with h | h
  · left; exact cr_eq (by omega) h
  · right
    have he : n + 1 = (cr n + 1) ^ 3 := by omega
    refine ⟨cr_eq (by omega) ?_, he⟩
    rw [he]; exact Nat.pow_lt_pow_left (by omega) (by norm_num)

lemma consA {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) (n k : ℕ) (hk : k ≤ n + 1) :
    elev (AA ε n) n k ≤ AA ε (n+1) k := by
  by_cases h2 : n < JJ ε ^ 3
  · have e : elev (AA ε n) n k = 0 := by
      rw [elev_congr (c' := fun _ => (0:ℝ)) (fun i _ => AA_small h2 i) hk, elev_const 0 hk]
    rw [e]
    by_cases h1 : n + 1 < JJ ε ^ 3
    · rw [AA_small h1]
    · rw [AA_eq (by omega) hk]
      exact R1 hε8 _ _ (by have := cr_le (n+1); omega)
  · push Not at h2
    have hn1 : JJ ε ^ 3 ≤ n + 1 := by omega
    rw [elev_congr (c' := elevIter (αf ε (cr n)) (cr n ^ 3) (n - cr n ^ 3))
      (fun i hi => AA_eq h2 hi) hk, AA_eq hn1 hk]
    have hc := cr_le n
    have hstep := cr_step n
    have hJ : JJ ε ≤ cr n := cr_ge h2
    have hj2 : (2:ℝ) ≤ cr n := (JJ_ge hε hJ).2
    set j := cr n with hj
    clear_value j
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hc
    have htn : j ^ 3 + t - j ^ 3 = t := by omega
    rw [htn]
    rcases hstep with hs | ⟨hs, he⟩
    · rw [hs, show j ^ 3 + t + 1 - j ^ 3 = t + 1 by omega]
      rfl
    · rw [hs, show j ^ 3 + t + 1 - (j + 1) ^ 3 = 0 by omega]
      have hj1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
      have hm1 : 1 ≤ j ^ 3 := Nat.one_le_pow _ _ hj1
      have hb := block_lower ε hm1 (t + 1) (k := k) (by omega)
      refine (le_of_eq ?_).trans (hb.trans (le_of_eq ?_))
      · rfl
      · simp only [αf, elevIter]
        congr 3

lemma consB {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) (n k : ℕ) (hk : k ≤ n + 1) :
    BB ε (n+1) k ≤ elev (BB ε n) n k := by
  by_cases h2 : n < JJ ε ^ 3
  · have e : elev (BB ε n) n k = 1 := by
      rw [elev_congr (c' := fun _ => (1:ℝ)) (fun i _ => BB_small h2 i) hk, elev_const 1 hk]
    rw [e]
    by_cases h1 : n + 1 < JJ ε ^ 3
    · rw [BB_small h1]
    · rw [BB_eq (by omega) hk]
      exact R3 hε hε8 (cr_ge (by omega)) _ (by have := cr_le (n+1); omega)
  · push Not at h2
    have hn1 : JJ ε ^ 3 ≤ n + 1 := by omega
    rw [elev_congr (c' := elevIter (βf ε (cr n)) (cr n ^ 3) (n - cr n ^ 3))
      (fun i hi => BB_eq h2 hi) hk, BB_eq hn1 hk]
    have hc := cr_le n
    have hstep := cr_step n
    have hJ : JJ ε ≤ cr n := cr_ge h2
    have hj2 : (2:ℝ) ≤ cr n := (JJ_ge hε hJ).2
    set j := cr n with hj
    clear_value j
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hc
    have htn : j ^ 3 + t - j ^ 3 = t := by omega
    rw [htn]
    rcases hstep with hs | ⟨hs, he⟩
    · rw [hs, show j ^ 3 + t + 1 - j ^ 3 = t + 1 by omega]
      rfl
    · rw [hs, show j ^ 3 + t + 1 - (j + 1) ^ 3 = 0 by omega]
      have hj1 : 2 ≤ j := by exact_mod_cast hj2
      have hm2 : 2 ≤ j ^ 3 := le_trans hj1 (Nat.le_self_pow (by norm_num) _)
      have htt : t + 1 = (j + 1) ^ 3 - j ^ 3 := by omega
      have hη : (0:ℝ) < 1 / (j : ℝ) ^ 2 := by positivity
      have hb := block_upper hε hε8 hm2 (t + 1) (cc_nonneg hε (j+1))
        (cc_anti hε (by omega)) hη
        (by rw [htt]; exact P2 hε hε8 hJ) (by rw [htt]; exact P3 hε hε8 hJ) (k := k) (by omega)
      refine (le_of_eq ?_).trans (hb.trans (le_of_eq ?_))
      · have : ((j ^ 3 + (t + 1) : ℕ) : ℝ) = (((j + 1) ^ 3 : ℕ) : ℝ) := by
          congr 1
        rw [this]
        show 1 * fK ε _ + _ = _
        rw [one_mul]
      · rfl

lemma AA_le_BB {ε : ℝ} (hε : 0 < ε) (n k : ℕ) : AA ε n k ≤ BB ε n k := by
  unfold AA BB
  split_ifs
  · norm_num
  · exact R2 hε _ _ _
  · exact le_rfl

lemma AA_nonneg {ε : ℝ} (hε8 : ε < 1/8) (n k : ℕ) : 0 ≤ AA ε n k := by
  unfold AA
  split_ifs with h1 h2
  · exact le_rfl
  · exact R1 hε8 _ _ (by have := cr_le n; omega)
  · exact le_rfl

lemma BB_le_one {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) (n k : ℕ) : BB ε n k ≤ 1 := by
  unfold BB
  split_ifs with h1 h2
  · exact le_rfl
  · exact R3 hε hε8 (cr_ge (by omega)) _ (by have := cr_le n; omega)
  · norm_num

lemma bern_AA {ε : ℝ} {n : ℕ} (hn : JJ ε ^ 3 ≤ n) (p : ℝ) :
    bern n (AA ε n) p = bern (cr n ^ 3) (αf ε (cr n)) p := by
  rw [bern_congr (fun i hi => AA_eq hn hi)]
  have := bern_iter (αf ε (cr n)) (cr n ^ 3) p (n - cr n ^ 3)
  rwa [Nat.add_sub_cancel' (cr_le n)] at this

lemma bern_BB {ε : ℝ} {n : ℕ} (hn : JJ ε ^ 3 ≤ n) (p : ℝ) :
    bern n (BB ε n) p = bern (cr n ^ 3) (βf ε (cr n)) p := by
  rw [bern_congr (fun i hi => BB_eq hn hi)]
  have := bern_iter (βf ε (cr n)) (cr n ^ 3) p (n - cr n ^ 3)
  rwa [Nat.add_sub_cancel' (cr_le n)] at this

lemma cr_pos {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : JJ ε ^ 3 ≤ n) : 1 ≤ cr n ^ 3 := by
  have := (JJ_ge hε (cr_ge hn)).2
  have : 1 ≤ cr n := by exact_mod_cast (show (1:ℝ) ≤ cr n by linarith)
  exact Nat.one_le_pow _ _ this

lemma low {ε : ℝ} (hε : 0 < ε) (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bern n (AA ε n) p ≤ 2 * p := by
  by_cases hn : n < JJ ε ^ 3
  · rw [bern_congr (c' := fun _ => (0:ℝ)) (fun i _ => AA_small hn i), bern_const]; linarith
  · push Not at hn
    rw [bern_AA hn]
    have hm := cr_pos hε hn
    calc bern (cr n ^ 3) (αf ε (cr n)) p
        ≤ bern (cr n ^ 3) (fun i => 0 + 2 * ((i:ℝ) / ((cr n ^ 3 : ℕ) : ℝ))) p :=
          bern_mono (fun i _ => by simp only [αf, fK]; linarith [min_le_left (2 * ((i:ℝ) / ((cr n ^ 3 : ℕ) : ℝ))) (1 - 2*ε)]) hp0 hp1
      _ = 2 * p := by rw [bern_lin hm]; ring

lemma monoB {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    bern (n+1) (BB ε (n+1)) p ≤ bern n (BB ε n) p := by
  rw [← bern_elev (BB ε n) n p]
  exact bern_mono (fun i hi => consB hε hε8 n i hi) hp0 hp1

lemma upp {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1/8) (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1/2 - 4*ε) : 2 * p ≤ bern n (BB ε n) p := by
  have hp1 : p ≤ 1 := by linarith
  have anti : Antitone (fun n => bern n (BB ε n) p) :=
    antitone_nat_of_succ_le (monoB hε hε8 hp0 hp1)
  have key : ∀ r : ℕ, 2 * p - bern n (BB ε n) p ≤ 1 / (ε * ((r:ℝ) + 1)) := by
    intro r
    set N := (JJ ε + n + r) ^ 3 with hN
    have hnN : n ≤ N := le_trans (by omega) (Nat.le_self_pow (by norm_num) (JJ ε + n + r))
    have hN0 : JJ ε ^ 3 ≤ N := Nat.pow_le_pow_left (by omega) 3
    have hcr : cr N = JJ ε + n + r := cr_eq le_rfl (Nat.pow_lt_pow_left (by omega) (by norm_num))
    have h1 : bern N (BB ε N) p ≤ bern n (BB ε n) p := anti hnN
    have h2 : bern N (AA ε N) p ≤ bern N (BB ε N) p :=
      bern_mono (fun i _ => AA_le_BB hε N i) hp0 hp1
    have h3 := bern_f_low hε (cr_pos hε hN0) hp0 hp
    rw [bern_AA hN0] at h2
    have e : bern (cr N ^ 3) (αf ε (cr N)) p =
        bern (cr N ^ 3) (fun i => min (2 * ((i:ℝ) / ((cr N ^ 3 : ℕ) : ℝ))) (1 - 2*ε)) p := rfl
    rw [e] at h2
    have h4 : 1 / (ε * ((cr N ^ 3 : ℕ) : ℝ)) ≤ 1 / (ε * ((r:ℝ) + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ hε.le
      rw [hcr]; push_cast
      have : (r:ℝ) + 1 ≤ (JJ ε : ℝ) + n + r := by
        have := (JJ_ge hε (le_refl (JJ ε))).2; have : (0:ℝ) ≤ n := by positivity
        linarith
      nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (r:ℝ)+1) this 3,
        show ((r:ℝ)+1) ≤ ((r:ℝ)+1)^3 from le_self_pow₀ (by linarith [(show (0:ℝ) ≤ r by positivity)]) (by norm_num)]
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt (show 0 < (2 * p - bern n (BB ε n) p) * ε by
    apply mul_pos (by linarith) hε)
  have := key r
  have e : 1 / (ε * ((r:ℝ) + 1)) = 1 / ((r:ℝ) + 1) / ε := by field_simp
  rw [e, le_div_iff₀ hε] at this
  linarith

lemma gap {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : JJ ε ^ 3 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1/2 - 4*ε) :
    bern n (BB ε n) p - bern n (AA ε n) p ≤ 6 / ε ^ 2 * ((n:ℝ) ^ (4/3 : ℝ))⁻¹ := by
  rw [bern_AA hn, bern_BB hn, ← npdb_bern_sub]
  set j := cr n with hj
  have hj1 : (2:ℝ) ≤ j := (JJ_ge hε (cr_ge hn)).2
  have e : (fun i => βf ε j i - αf ε j i) =
      fun i : ℕ => cc ε j * (fun i : ℕ => max 0 ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ) - (1/2 - 3*ε))) i := by
    funext i; simp only [βf, αf, rK]; ring
  rw [e, npdb_bern_smul]
  have hr := bern_r1 hε (cr_pos hε hn) hp0 hp
  have hcc := cc_nonneg hε j
  have hb : cc ε j * bern (j ^ 3) (fun i => max 0 ((i:ℝ) / ((j ^ 3 : ℕ) : ℝ) - (1/2 - 3*ε))) p ≤
      cc ε j * (1 / (16 * ε * ((j ^ 3 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hr hcc
  refine hb.trans ?_
  have hjn := npd_cube_rpow (j := j) (n := n) (by exact_mod_cast (show (1:ℝ) ≤ j by linarith))
    (lt_cr n)
  have hnpos : (0:ℝ) < (n:ℝ) ^ (4/3 : ℝ) := by
    apply Real.rpow_pos_of_pos
    have := cr_pos hε hn; have : 1 ≤ n := le_trans this (cr_le n)
    exact_mod_cast this
  unfold cc
  push_cast
  have hj0 : (0:ℝ) < j := by linarith
  rw [show 6 / ε / (j:ℝ) * (1 / (16 * ε * (j:ℝ) ^ 3)) = 3 / (8 * ε ^ 2 * (j:ℝ) ^ 4) by
    field_simp; ring]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hnpos]
  have : 6 / ε ^ 2 * (8 * ε ^ 2 * (j:ℝ) ^ 4) = 48 * (j:ℝ) ^ 4 := by field_simp; ring
  linarith

end NPDM

namespace NPDM
open NPDRed NPDB NPDE

lemma gapAll {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/2 - 4*ε) (N : ℕ) :
    ∑ n ∈ Finset.range N, (bern n (BB ε n) p - bern n (AA ε n) p) ≤
      ((JJ ε ^ 3 : ℕ) : ℝ) + 6 / ε ^ 2 * ∑' n : ℕ, ((n:ℝ) ^ (4/3 : ℝ))⁻¹ := by
  apply npd_summ_rpow _ (JJ ε ^ 3) (6 / ε ^ 2) (by positivity)
  · intro n hn
    rw [bern_congr (c' := fun _ => (1:ℝ)) (fun i _ => BB_small hn i),
      bern_congr (c' := fun _ => (0:ℝ)) (fun i _ => AA_small hn i), bern_const, bern_const]
    norm_num
  · intro n hn
    exact gap hε hn hp0 hp

def sandwich (ε : ℝ) (hε : 0 < ε) (hε8 : ε < 1/8) :
    CoeffSandwich 0 (1/2 - 4*ε) (fun p => 2 * p) where
  A := AA ε
  B := BB ε
  C := ((JJ ε ^ 3 : ℕ) : ℝ) + 6 / ε ^ 2 * ∑' n : ℕ, ((n:ℝ) ^ (4/3 : ℝ))⁻¹
  A_nonneg := AA_nonneg hε8
  A_le_B := AA_le_BB hε
  B_le_one := BB_le_one hε hε8
  A_cons := by
    intro n k hk
    have h := consA hε hε8 n k hk
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [elev, div_le_iff₀ hn] at h
    linarith
  B_cons := by
    intro n k hk
    have h := consB hε hε8 n k hk
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [elev, le_div_iff₀ hn] at h
    linarith
  low := by
    intro p hp n
    exact low hε n hp.1 (by linarith [hp.2])
  upp := by
    intro p hp n
    exact upp hε hε8 n hp.1 hp.2
  summ := by
    intro p hp N
    exact gapAll hε hp.1 hp.2 N

end NPDM

theorem solution (ε : ℝ) (hε : 0 < ε) (hε8 : ε < 1/8) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ Set.Icc 0 (1/2 - 4*ε),
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (2 * p) ∧
      factoryCost F p ≤ ENNReal.ofReal C := by
  obtain ⟨F, Cf, -, hF⟩ :=
    NPDRed.factory_of_coeffSandwich (NPDM.sandwich ε hε hε8) le_rfl (by linarith)
  exact ⟨F, Cf, hF⟩
