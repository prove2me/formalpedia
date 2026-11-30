-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_bomb_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:04:30.487733+00:00
-- url     : https://prove2.me/submissions/c89db299-10b2-407d-b368-848b9b33205b

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore
import Theorems.hex_c4.hex_d9.Thm_FluidGreedyMatching_CliqueBomb_fl_engine
import Theorems.hex_7e.hex_7c.Thm_FluidGreedyMatching_CliqueBomb_fl_step_support
import Theorems.hex_f8.hex_35.Thm_FluidGreedyMatching_CliqueBomb_fl_drift
import Theorems.hex_ae.hex_9f.Thm_FluidGreedyMatching_CliqueBomb_fl_end_phase
import Theorems.hex_b8.hex_46.Thm_FluidGreedyMatching_CliqueBomb_fl_drift_approx
import Theorems.hex_5e.hex_99.Thm_FluidGreedyMatching_CliqueBomb_fl_limDrift_lipschitz
import Theorems.hex_e1.hex_0c.Thm_FluidGreedyMatching_CliqueBomb_fl_trajectory
import Theorems.hex_5d.hex_1c.Thm_FluidGreedyMatching_CliqueBomb_fl_limits
import Theorems.hex_d7.hex_a7.Thm_FluidGreedyMatching_CliqueBomb_fl_matching_number

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb

namespace FLAsm

theorem pexp_sub_const {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) (a : ℝ) :
    pexp μ (fun x => f x - a) = pexp μ f - a := by
  have h := pexp_add μ f (fun _ => -a)
  simp only [pexp_const] at h
  rw [show (fun x => f x - a) = (fun x => f x + -a) by funext x; ring, h]; ring

theorem pexp_abs_le {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    |pexp μ f| ≤ pexp μ (fun x => |f x|) := by
  rw [abs_le]
  constructor
  · have h1 := pexp_mono μ (fun x => -|f x|) f (fun x _ => neg_abs_le (f x))
    have h2 := pexp_const_mul μ (-1) (fun x => |f x|)
    simp only [neg_one_mul] at h2
    linarith
  · exact pexp_mono μ f (fun x => |f x|) (fun x _ => le_abs_self (f x))

theorem card_bv (n m : ℕ) : Fintype.card (BombVertex n m) = 4 * n + 2 * m := by
  simp [BombVertex, Fintype.card_sum, Fintype.card_prod]

theorem sat_one (n : ℕ) : satellites 1 n = n := by
  simp [satellites]

theorem hubClassCount_le {n m : ℕ} (U : Finset (BombVertex n m)) (c : Fin 4) :
    hubClassCount U c ≤ n := by
  classical
  unfold hubClassCount
  convert Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  simp

theorem pairCount_le {n m : ℕ} (U : Finset (BombVertex n m)) (p q : Bool) :
    pairCount U p q ≤ m := by
  classical
  unfold pairCount
  convert Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
  simp

theorem counts_nonneg {n m : ℕ} (S : RunState (BombVertex n m)) (i : Fin 8) :
    0 ≤ bombCounts S i := by
  fin_cases i <;> simp [bombCounts]

theorem counts_le {n m : ℕ} (S : RunState (BombVertex n m)) (hS : BombInv S) (i : Fin 8) :
    bombCounts S i ≤ 3 * ((n : ℝ) + m) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 := hS.2.2.2
  have e0 : (hubClassCount S.1 0 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 0
  have e1 : (hubClassCount S.1 1 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 1
  have e2 : (hubClassCount S.1 2 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 2
  have e3 : (hubClassCount S.1 3 : ℝ) ≤ n := by exact_mod_cast hubClassCount_le S.1 3
  have e4 : (pairCount S.1 true true : ℝ) ≤ m := by exact_mod_cast pairCount_le S.1 true true
  have e5 : (pairCount S.1 true false : ℝ) ≤ m := by exact_mod_cast pairCount_le S.1 true false
  have e6 : (pairCount S.1 false true : ℝ) ≤ m := by exact_mod_cast pairCount_le S.1 false true
  have e7 : (2 * S.2.card : ℝ) ≤ 4 * n + 2 * m := by
    have : 2 * S.2.card ≤ 4 * n + 2 * m := by omega
    exact_mod_cast this
  fin_cases i <;> simp [bombCounts] <;> linarith

theorem counts_init (n m : ℕ) :
    bombCounts ((Finset.univ, ∅) : RunState (BombVertex n m)) =
      ![(n : ℝ), n, n, n, m, 0, 0, 0] := by
  classical
  funext i
  fin_cases i <;> simp [bombCounts, hubClassCount, pairCount]

theorem inv_of_support (σ : ℝ) (κ : Bool) (n : ℕ) (t : ℕ)
    (S : RunState (BombVertex n (satellites σ n)))
    (h : iterLaw (stepLaw (doubleBomb σ κ n) none) (Finset.univ, ∅) t S ≠ 0) : BombInv S := by
  induction t generalizing S with
  | zero =>
    simp only [iterLaw, ne_eq, PMF.pure_apply, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    subst h; exact (fl_step_support σ κ n).1
  | succ t ih =>
    have h' : S ∈ ((iterLaw (stepLaw (doubleBomb σ κ n) none) (Finset.univ, ∅) t).bind
        (stepLaw (doubleBomb σ κ n) none)).support := (PMF.mem_support_iff _ _).2 h
    rw [PMF.mem_support_bind_iff] at h'
    obtain ⟨S₀, hS₀, hS⟩ := h'
    exact ((fl_step_support σ κ n).2 S₀ S (ih S₀ ((PMF.mem_support_iff _ _).1 hS₀))
      ((PMF.mem_support_iff _ _).1 hS)).1

/-- Expected final matching given the state at an intermediate time. -/
theorem inner_bound (n : ℕ) (t₁ : ℕ) (ht₁ : t₁ ≤ Fintype.card (BombVertex n (satellites 1 n)))
    (S : RunState (BombVertex n (satellites 1 n)))
    (hS : iterLaw (stepLaw (doubleBomb 1 true n) none) (Finset.univ, ∅) t₁ S ≠ 0) :
    |pexp (iterLaw (stepLaw (doubleBomb 1 true n) none) S
        (Fintype.card (BombVertex n (satellites 1 n)) - t₁)) (fun S' => (S'.2.card : ℝ)) -
      (bombCounts S 7 + bombCounts S 4)| ≤ bombCounts S 0 + bombCounts S 1 := by
  have hinv := inv_of_support 1 true n t₁ S hS
  have hend := fl_end_phase 1 true n
  have hterm := hend.1 _ _ t₁ hS
  simp only [Finset.card_univ] at hterm
  set s := Fintype.card (BombVertex n (satellites 1 n)) - t₁ with hs
  have hc : S.1.card + t₁ ≤ Fintype.card (BombVertex n (satellites 1 n)) := by
    rcases hterm with h' | h'
    · rw [h']; simpa using ht₁
    · exact h'
  have hfin : ∀ S', iterLaw (stepLaw (doubleBomb 1 true n) none) S s S' ≠ 0 →
      |(S'.2.card : ℝ) - S.2.card - pairCount S.1 true true| ≤
        (hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1 := by
    intro S' hS'
    apply hend.2 S S' s hinv.2.2.1 hS'
    rcases hend.1 S S' s hS' with h | h
    · exact h
    · exact Finset.card_eq_zero.1 (by omega)
  simp only [bombCounts, Fin.isValue, Matrix.cons_val, Fin.reduceFinMk, Matrix.cons_val_zero,
    Fin.mk_one, Matrix.cons_val_one]
  rw [abs_le]
  constructor
  · have := pexp_mono (iterLaw (stepLaw (doubleBomb 1 true n) none) S s)
      (fun _ => (S.2.card : ℝ) + pairCount S.1 true true -
        ((hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1))
      (fun S' : RunState (BombVertex n (satellites 1 n)) => (S'.2.card : ℝ))
      (fun S' hS' => by have := (abs_le.1 (hfin S' hS')).1; linarith)
    rw [pexp_const] at this; linarith
  · have := pexp_mono (iterLaw (stepLaw (doubleBomb 1 true n) none) S s)
      (fun S' : RunState (BombVertex n (satellites 1 n)) => (S'.2.card : ℝ)) (fun _ => (S.2.card : ℝ) +
        pairCount S.1 true true + ((hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1))
      (fun S' hS' => by have := (abs_le.1 (hfin S' hS')).2; linarith)
    rw [pexp_const] at this; linarith

theorem hubAsRatio_pos (R : ℝ) (hR : 1 ≤ R) : 0 < hubAsRatio R := by
  unfold hubAsRatio gamma
  have h1 : 0 < R⁻¹ ^ 2 := by positivity
  have h2 : 0 < Real.sqrt ((R ^ 2 + 3 * R + 3) / 7) := Real.sqrt_pos.2 (by positivity)
  have h3 := Real.exp_pos ((theta R - theta 1) / Real.sqrt 3)
  positivity

theorem coord_le_sqrt {k : ℕ} (v : Fin k → ℝ) (j : Fin k) :
    |v j| ≤ Real.sqrt (∑ i, v i ^ 2) := by
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
    (Finset.mem_univ j)

theorem one_add_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (t : ℕ) : (1 + x) ^ t ≤ Real.exp (x * t) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) t

set_option maxHeartbeats 4000000 in
/-- The core estimate for a fixed trajectory cutoff `R`. -/
theorem core (R : ℝ) (hR : 1 < R) (δ : ℝ) (hδ0 : 0 < δ) (hδe : δ ≤ hubAsRatio R / 2)
    (hδ1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      |expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ) - (trajR R 7 + trajR R 4)|
        ≤ 2 * hubAsRatio R + 5 * δ := by
  obtain ⟨T, K, ζ, hT0, hT6, hK0, hζ0, hζT, hζbox, hζlip, hζcons⟩ := fl_trajectory R hR
  set e := hubAsRatio R / 2 with he_def
  have hhR := hubAsRatio_pos R hR.le
  have he : 0 < e := by rw [he_def]; linarith
  obtain ⟨C, hC0, hC⟩ := fl_drift_approx true e he
  obtain ⟨L, hL0, hL⟩ := fl_limDrift_lipschitz true e he
  set A : ℝ := 16 * L + 8 * (C + K) with hA
  set Bc : ℝ := 6 * (8 * (C + K) + 8 * (2 + K) ^ 2) with hBc
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  clear_value A Bc
  -- the error terms vanish
  have hsmall : Tendsto (fun n : ℕ => 4 * K / ((n + 1 : ℕ) : ℝ) +
      30 * (Real.exp (A * T) * Bc / (δ ^ 2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine this.congr (fun n => ?_)
      push_cast; rw [one_div]
    have h2 := (h1.const_mul (4 * K)).add (h1.const_mul (30 * (Real.exp (A * T) * Bc / δ ^ 2)))
    simp only [mul_zero, add_zero] at h2
    refine h2.congr (fun n => ?_)
    have : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  filter_upwards [hsmall.eventually (ge_mem_nhds hδ0)] with n hn
  -- notation
  set Nn : ℕ := n + 1 with hNn
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hN0 : (0 : ℝ) < N := by linarith
  set m := satellites 1 Nn with hm
  have hmN : m = Nn := sat_one Nn
  set G := doubleBomb 1 true Nn with hG
  set step := stepLaw G none with hstep
  set x₀ : RunState (BombVertex Nn m) := (Finset.univ, ∅) with hx₀
  set t₁ : ℕ := ⌊N * T⌋₊ with ht₁
  have ht₁le : (t₁ : ℝ) ≤ N * T := Nat.floor_le (by positivity)
  have ht₁gt : N * T < t₁ + 1 := Nat.lt_floor_add_one _
  clear_value t₁
  have hcardV : Fintype.card (BombVertex Nn m) = 6 * Nn := by rw [card_bv, hmN]; ring
  have ht₁V : t₁ ≤ Fintype.card (BombVertex Nn m) := by
    rw [hcardV]
    have : (t₁ : ℝ) ≤ 6 * Nn := by
      calc (t₁ : ℝ) ≤ N * T := ht₁le
        _ ≤ N * 6 := by gcongr
        _ = 6 * Nn := by simp only [hN, hNn]; ring
    exact_mod_cast this
  set z : ℕ → Vec 8 := fun t => N • ζ (t / N) with hz
  clear_value z
  -- time points
  have htime : ∀ t : ℕ, t ≤ t₁ → (t : ℝ) / N ∈ Set.Icc 0 T := by
    intro t ht
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN0]
    have : (t : ℝ) ≤ t₁ := by exact_mod_cast ht
    linarith
  -- engine
  have hR0 : (0 : ℝ) < (δ * N) ^ 2 := by positivity
  have heng := fl_engine step x₀ (fun S => bombCounts S) z BombInv
    (fl_step_support 1 true Nn).1
    (fun x y hx hxy => ((fl_step_support 1 true Nn).2 x y hx hxy).1)
    (L / N) ((C + K) / N) (2 + K) ((δ * N) ^ 2) (by positivity) (by positivity) hR0 t₁
    (by
      intro t ht x y hx hxy i
      have hj := ((fl_step_support 1 true Nn).2 x y hx hxy).2 i
      have hzt : |z (t + 1) i - z t i| ≤ K := by
        simp only [hz, Pi.smul_apply, smul_eq_mul]
        have hl := hζlip _ (htime (t + 1) ht) _ (htime t ht.le)
        have hc : |ζ (((t + 1 : ℕ) : ℝ) / N) i - ζ ((t : ℝ) / N) i| ≤
            ‖ζ (((t + 1 : ℕ) : ℝ) / N) - ζ ((t : ℝ) / N)‖ := by
          have := norm_le_pi_norm (ζ (((t + 1 : ℕ) : ℝ) / N) - ζ ((t : ℝ) / N)) i
          rwa [Pi.sub_apply, Real.norm_eq_abs] at this
        have hdiff : |((t + 1 : ℕ) : ℝ) / N - (t : ℝ) / N| = 1 / N := by
          rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        rw [hdiff] at hl
        rw [← mul_sub, abs_mul, abs_of_pos hN0]
        calc N * |ζ (((t + 1 : ℕ) : ℝ) / N) i - ζ ((t : ℝ) / N) i| ≤ N * (K * (1 / N)) := by
              gcongr; linarith
          _ = K := by field_simp
      calc |bombCounts y i - bombCounts x i - (z (t + 1) i - z t i)|
          ≤ |bombCounts y i - bombCounts x i| + |z (t + 1) i - z t i| := abs_sub _ _
        _ ≤ 2 + K := by linarith)
    (by
      intro t ht x hx hΦ i
      set Φ := ∑ j, (bombCounts x j - z t j) ^ 2 with hΦdef
      have hτ := htime t ht.le
      have hτ1 := htime (t + 1) ht
      have hsq : Real.sqrt Φ ≤ δ * N := by
        rw [Real.sqrt_le_left (by positivity)]; exact hΦ
      have hco : ∀ j, |bombCounts x j - N * ζ ((t : ℝ) / N) j| ≤ Real.sqrt Φ := by
        intro j
        have h := coord_le_sqrt (fun j => bombCounts x j - z t j) j
        have hzt : z t j = N * ζ ((t : ℝ) / N) j := by simp only [hz, Pi.smul_apply, smul_eq_mul]
        rw [← hzt]; exact h
      -- the rescaled counts lie in the box
      have hζt := hζbox _ hτ
      have hbox : inBox e (N⁻¹ • bombCounts x) := by
        have hbd : ∀ j, |N⁻¹ * bombCounts x j - ζ ((t : ℝ) / N) j| ≤ δ := by
          intro j
          have h1 := hco j
          rw [show N⁻¹ * bombCounts x j - ζ ((t : ℝ) / N) j =
            N⁻¹ * (bombCounts x j - N * ζ ((t : ℝ) / N) j) by field_simp, abs_mul,
            abs_of_pos (inv_pos.2 hN0)]
          calc N⁻¹ * |bombCounts x j - N * ζ (↑t / N) j| ≤ N⁻¹ * (δ * N) := by
                gcongr; linarith
            _ = δ := by field_simp
        refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 hN0.le) (counts_nonneg x j)
        · simp only [Pi.smul_apply, smul_eq_mul]
          have := (abs_le.1 (hbd j)).2; linarith [(hζt.1 j).2]
        · simp only [Pi.smul_apply, smul_eq_mul]
          have := (abs_le.1 (hbd 0)).1; linarith [hζt.2.1]
        · simp only [Pi.smul_apply, smul_eq_mul]
          have := (abs_le.1 (hbd 1)).1; linarith [hζt.2.2]
      have hzbox : inBox e (ζ ((t : ℝ) / N)) :=
        ⟨fun j => ⟨(hζt.1 j).1, by linarith [(hζt.1 j).2]⟩, by linarith [hζt.2.1],
          by linarith [hζt.2.2]⟩
      -- hubs are nonempty
      have hub : ∀ j : Fin 4, (j = 0 ∨ j = 1) → 1 ≤ hubClassCount x.1 j := by
        intro j hj
        have hpos : 0 < (hubClassCount x.1 j : ℝ) := by
          rcases hj with rfl | rfl
          · have h : e ≤ N⁻¹ * bombCounts x 0 := hbox.2.1
            have h' : bombCounts x 0 = (hubClassCount x.1 0 : ℝ) := rfl
            rw [h'] at h
            have : 0 < N⁻¹ * (hubClassCount x.1 0 : ℝ) := by linarith
            exact pos_of_mul_pos_right this (inv_nonneg.2 hN0.le)
          · have h : e ≤ N⁻¹ * bombCounts x 1 := hbox.2.2
            have h' : bombCounts x 1 = (hubClassCount x.1 1 : ℝ) := rfl
            rw [h'] at h
            have : 0 < N⁻¹ * (hubClassCount x.1 1 : ℝ) := by linarith
            exact pos_of_mul_pos_right this (inv_nonneg.2 hN0.le)
        exact_mod_cast hpos
      have hdr := fl_drift 1 true Nn x hx (hub 0 (Or.inl rfl)) (hub 1 (Or.inr rfl)) i
      rw [hdr]
      -- three error terms
      have e1 := hC N (bombCounts x) hN0 hbox i
      have e2 := hL (N⁻¹ • bombCounts x) (ζ ((t : ℝ) / N)) hbox hzbox i
      have hnorm : ‖N⁻¹ • bombCounts x - ζ ((t : ℝ) / N)‖ ≤ Real.sqrt Φ / N := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
        rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          show N⁻¹ * bombCounts x j - ζ ((t : ℝ) / N) j =
            (bombCounts x j - N * ζ ((t : ℝ) / N) j) / N by field_simp, abs_div,
          abs_of_pos hN0]
        exact div_le_div_of_nonneg_right (hco j) hN0.le
      have e3 : |limDrift true (ζ ((t : ℝ) / N)) i - (z (t + 1) i - z t i)| ≤ K / N := by
        have hc := hζcons ((t : ℝ) / N) (1 / N) hτ.1 (by positivity) (by
          have := hτ1.2
          rw [show ((t + 1 : ℕ) : ℝ) / N = (t : ℝ) / N + 1 / N by push_cast; ring] at this
          exact this)
        have hc' : |ζ ((t : ℝ) / N + 1 / N) i - ζ ((t : ℝ) / N) i -
            1 / N * limDrift true (ζ ((t : ℝ) / N)) i| ≤ K * (1 / N) ^ 2 := by
          have := norm_le_pi_norm (ζ ((t : ℝ) / N + 1 / N) - ζ ((t : ℝ) / N) -
            (1 / N) • limDrift true (ζ ((t : ℝ) / N))) i
          rw [Real.norm_eq_abs] at this
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        have hzz : z (t + 1) i - z t i = N * (ζ ((t : ℝ) / N + 1 / N) i - ζ ((t : ℝ) / N) i) := by
          simp only [hz, Pi.smul_apply, smul_eq_mul]
          rw [show ((t + 1 : ℕ) : ℝ) / N = (t : ℝ) / N + 1 / N by push_cast; ring]
          ring
        rw [hzz]
        have : limDrift true (ζ (↑t / N)) i - N * (ζ (↑t / N + 1 / N) i - ζ (↑t / N) i) =
            -(N * (ζ ((t : ℝ) / N + 1 / N) i - ζ ((t : ℝ) / N) i -
              1 / N * limDrift true (ζ ((t : ℝ) / N)) i)) := by field_simp; ring
        rw [this, abs_neg, abs_mul, abs_of_pos hN0]
        calc N * |ζ (↑t / N + 1 / N) i - ζ (↑t / N) i - 1 / N * limDrift true (ζ (↑t / N)) i|
            ≤ N * (K * (1 / N) ^ 2) := by gcongr
          _ = K / N := by field_simp
      have e2' : |limDrift true (N⁻¹ • bombCounts x) i - limDrift true (ζ ((t : ℝ) / N)) i| ≤
          L / N * Real.sqrt Φ := by
        calc _ ≤ L * ‖N⁻¹ • bombCounts x - ζ ((t : ℝ) / N)‖ := e2
          _ ≤ L * (Real.sqrt Φ / N) := by gcongr
          _ = L / N * Real.sqrt Φ := by ring
      have tri : |exactDrift true (bombCounts x) i - (z (t + 1) i - z t i)| ≤
          |exactDrift true (bombCounts x) i - limDrift true (N⁻¹ • bombCounts x) i| +
          |limDrift true (N⁻¹ • bombCounts x) i - limDrift true (ζ ((t : ℝ) / N)) i| +
          |limDrift true (ζ ((t : ℝ) / N)) i - (z (t + 1) i - z t i)| := by
        have := abs_sub_le (exactDrift true (bombCounts x) i) (limDrift true (N⁻¹ • bombCounts x) i)
          (z (t + 1) i - z t i)
        have := abs_sub_le (limDrift true (N⁻¹ • bombCounts x) i) (limDrift true (ζ ((t : ℝ) / N)) i)
          (z (t + 1) i - z t i)
        linarith
      rw [show (C + K) / N = C / N + K / N by ring]
      linarith)
  -- the exit probability
  have hΦ0 : ∑ j, (bombCounts x₀ j - z 0 j) ^ 2 = 0 := by
    have hc0 : bombCounts x₀ = ![(Nn : ℝ), Nn, Nn, Nn, m, 0, 0, 0] := counts_init Nn m
    have hNN : (Nn : ℝ) = N := rfl
    have hmm : (m : ℝ) = N := by rw [hmN]
    rw [hc0]
    simp only [hz, CharP.cast_eq_zero, zero_div, hζ0, Fin.sum_univ_eight, hNN, hmm]
    simp
  have hpow : (1 + 2 * ((8 : ℕ) : ℝ) * (L / N) + ((8 : ℕ) : ℝ) * ((C + K) / N)) ^ t₁ ≤
      Real.exp (A * T) := by
    have h1 : 1 + 2 * ((8 : ℕ) : ℝ) * (L / N) + ((8 : ℕ) : ℝ) * ((C + K) / N) = 1 + A / N := by
      rw [hA]; push_cast; ring
    rw [h1]
    calc (1 + A / N) ^ t₁ ≤ Real.exp (A / N * t₁) := one_add_pow_le_exp _ (by positivity) _
      _ ≤ Real.exp (A * T) := by
        apply Real.exp_le_exp.2
        rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
        calc A * t₁ ≤ A * (N * T) := by gcongr
          _ = A * T * N := by ring
  have hlin : (t₁ : ℝ) * (((8 : ℕ) : ℝ) * ((C + K) / N) + ((8 : ℕ) : ℝ) * (2 + K) ^ 2) ≤
      N * Bc := by
    have h1 : (C + K) / N ≤ C + K := div_le_self (by positivity) hN1
    have h2 : (t₁ : ℝ) ≤ 6 * N :=
      calc (t₁ : ℝ) ≤ N * T := ht₁le
        _ ≤ N * 6 := mul_le_mul_of_nonneg_left hT6 hN0.le
        _ = 6 * N := by ring
    rw [hBc]; push_cast
    calc (t₁ : ℝ) * (8 * ((C + K) / N) + 8 * (2 + K) ^ 2) ≤ (6 * N) * (8 * (C + K) + 8 * (2 + K) ^ 2) := by
          apply mul_le_mul h2 (by linarith) (by positivity) (by positivity)
      _ = N * (6 * (8 * (C + K) + 8 * (2 + K) ^ 2)) := by ring
  set P := pexp (iterLaw step x₀ t₁)
    (fun x => if (δ * N) ^ 2 < ∑ j, (bombCounts x j - z t₁ j) ^ 2 then (1 : ℝ) else 0) with hPdef
  have hP : P ≤ Real.exp (A * T) * Bc / (δ ^ 2 * N) := by
    have h0 := heng
    beta_reduce at h0
    rw [hΦ0, zero_add] at h0
    refine h0.trans ?_
    have hlin0 : 0 ≤ (t₁ : ℝ) * (((8 : ℕ) : ℝ) * ((C + K) / N) + ((8 : ℕ) : ℝ) * (2 + K) ^ 2) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      have h1 : 0 ≤ (C + K) / N := div_nonneg (by linarith) hN0.le
      have h2 : (0 : ℝ) ≤ ((8 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact add_nonneg (mul_nonneg h2 h1) (mul_nonneg h2 (sq_nonneg _))
    have hm := mul_le_mul hpow hlin hlin0 (Real.exp_pos _).le
    have hd := div_le_div_of_nonneg_right hm (sq_nonneg (δ * N))
    refine hd.trans (le_of_eq ?_)
    field_simp
  -- the expectation
  have hE : expectedSize G = pexp (iterLaw step x₀ t₁) (fun S =>
      pexp (iterLaw step S (Fintype.card (BombVertex Nn m) - t₁)) (fun S' => (S'.2.card : ℝ))) := by
    have hsplit : Fintype.card (BombVertex Nn m) = t₁ + (Fintype.card (BombVertex Nn m) - t₁) :=
      (Nat.add_sub_cancel' ht₁V).symm
    rw [expectedSize_eq_pexp, runLaw_eq_iterLaw,
      show iterLaw (stepLaw G none) (Finset.univ, ∅) (Fintype.card (BombVertex Nn m)) =
        iterLaw step x₀ (t₁ + (Fintype.card (BombVertex Nn m) - t₁)) by rw [← hsplit],
      iterLaw_add, pexp_bind]
  set g : RunState (BombVertex Nn m) → ℝ := fun S =>
    pexp (iterLaw step S (Fintype.card (BombVertex Nn m) - t₁)) (fun S' => (S'.2.card : ℝ))
    with hg
  set Λ := trajR R 7 + trajR R 4 with hΛ
  have hζTb := hζbox T ⟨hT0.le, le_rfl⟩
  have htr : ∀ j, 0 ≤ trajR R j ∧ trajR R j ≤ 2 := by rw [← hζT]; exact hζTb.1
  have htr0 : trajR R 0 = hubAsRatio R := by simp [trajR]
  have htr1 : trajR R 1 = hubAsRatio R := by simp [trajR]
  set A0 := 2 * hubAsRatio R + 4 * δ + 4 * K / N with hA0def
  have hpt : ∀ S, iterLaw step x₀ t₁ S ≠ 0 → |g S / N - Λ| ≤
      A0 + 30 * (if (δ * N) ^ 2 < ∑ j, (bombCounts S j - z t₁ j) ^ 2 then (1 : ℝ) else 0) := by
    intro S hS
    have hin := inner_bound Nn t₁ ht₁V S hS
    have hinv := inv_of_support 1 true Nn t₁ S hS
    have hcle : ∀ j, bombCounts S j ≤ 6 * N := by
      intro j
      have := counts_le S hinv j
      have hmm : (m : ℝ) = N := by rw [hmN]
      have hNN : (Nn : ℝ) = N := rfl
      rw [hmm, hNN] at this; linarith
    have hc0 := counts_nonneg S
    have hA0nn : 0 ≤ A0 := by
      rw [hA0def]; have := div_nonneg (by linarith : (0:ℝ) ≤ 4 * K) hN0.le; linarith
    have key : |g S / N - Λ| ≤ (bombCounts S 0 + bombCounts S 1) / N +
        |(bombCounts S 7 + bombCounts S 4) / N - Λ| := by
      have h1 : g S / N - Λ = (g S - (bombCounts S 7 + bombCounts S 4)) / N +
          ((bombCounts S 7 + bombCounts S 4) / N - Λ) := by field_simp; ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      gcongr
      rw [abs_div, abs_of_pos hN0]
      exact div_le_div_of_nonneg_right hin hN0.le
    by_cases hbad : (δ * N) ^ 2 < ∑ j, (bombCounts S j - z t₁ j) ^ 2
    · -- bad event: crude bound
      rw [if_pos hbad]
      refine key.trans ?_
      have hΛ0 : 0 ≤ Λ := by rw [hΛ]; linarith [(htr 7).1, (htr 4).1]
      have hΛ4 : Λ ≤ 4 := by rw [hΛ]; linarith [(htr 7).2, (htr 4).2]
      have hq : (bombCounts S 7 + bombCounts S 4) / N ≤ 12 := by
        rw [div_le_iff₀ hN0]; linarith [hcle 7, hcle 4]
      have hq0 : 0 ≤ (bombCounts S 7 + bombCounts S 4) / N :=
        div_nonneg (add_nonneg (hc0 7) (hc0 4)) hN0.le
      have hh : (bombCounts S 0 + bombCounts S 1) / N ≤ 12 := by
        rw [div_le_iff₀ hN0]; linarith [hcle 0, hcle 1]
      have : |(bombCounts S 7 + bombCounts S 4) / N - Λ| ≤ 12 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · -- good event
      rw [if_neg hbad]
      push Not at hbad
      have hsq : Real.sqrt (∑ j, (bombCounts S j - z t₁ j) ^ 2) ≤ δ * N := by
        rw [Real.sqrt_le_left (by positivity)]; exact hbad
      have hT1 : |(t₁ : ℝ) / N - T| ≤ 1 / N := by
        rw [abs_le]; constructor
        · have h1 : (t₁ : ℝ) / N - T = ((t₁ : ℝ) - N * T) / N := by field_simp
          have h2 := div_le_div_of_nonneg_right (show (-1 : ℝ) ≤ t₁ - N * T by linarith) hN0.le
          rw [neg_div] at h2
          rw [h1]; linarith
        · have : (t₁ : ℝ) / N ≤ T := (htime t₁ le_rfl).2
          have : (0 : ℝ) ≤ 1 / N := by positivity
          linarith
      have hlipT := hζlip _ (htime t₁ le_rfl) T ⟨hT0.le, le_rfl⟩
      have hcoord : ∀ j, |bombCounts S j / N - trajR R j| ≤ δ + K / N := by
        intro j
        have h1 : |bombCounts S j - z t₁ j| ≤ δ * N :=
          (coord_le_sqrt (fun j => bombCounts S j - z t₁ j) j).trans hsq
        have hzt : z t₁ j = N * ζ ((t₁ : ℝ) / N) j := by simp only [hz, Pi.smul_apply, smul_eq_mul]
        rw [hzt] at h1
        have h2 : |ζ ((t₁ : ℝ) / N) j - ζ T j| ≤ K / N := by
          have := norm_le_pi_norm (ζ ((t₁ : ℝ) / N) - ζ T) j
          rw [Pi.sub_apply, Real.norm_eq_abs] at this
          calc _ ≤ _ := this
            _ ≤ K * |(t₁ : ℝ) / N - T| := hlipT
            _ ≤ K * (1 / N) := by gcongr
            _ = K / N := by ring
        rw [hζT] at h2
        have h3 : bombCounts S j / N - trajR R j = (bombCounts S j - N * ζ ((t₁ : ℝ) / N) j) / N +
            (ζ ((t₁ : ℝ) / N) j - trajR R j) := by field_simp; ring
        rw [h3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hN0]
        have : |bombCounts S j - N * ζ (↑t₁ / N) j| / N ≤ δ := by
          rw [div_le_iff₀ hN0]; linarith
        linarith
      refine key.trans ?_
      have e0 := hcoord 0; have e1 := hcoord 1; have e4 := hcoord 4; have e7 := hcoord 7
      rw [htr0] at e0; rw [htr1] at e1
      have hh : (bombCounts S 0 + bombCounts S 1) / N ≤ 2 * hubAsRatio R + 2 * (δ + K / N) := by
        rw [add_div]
        have := (abs_le.1 e0).2; have := (abs_le.1 e1).2; linarith
      have hq : |(bombCounts S 7 + bombCounts S 4) / N - Λ| ≤ 2 * (δ + K / N) := by
        rw [hΛ, add_div,
          show bombCounts S 7 / N + bombCounts S 4 / N - (trajR R 7 + trajR R 4) =
            (bombCounts S 7 / N - trajR R 7) + (bombCounts S 4 / N - trajR R 4) by ring]
        refine (abs_add_le _ _).trans ?_
        linarith
      have : 4 * K / N = 4 * (K / N) := by ring
      rw [hA0def]; linarith
  have hfin : |expectedSize G / N - Λ| ≤ A0 + 30 * P := by
    rw [hE]
    have h1 : pexp (iterLaw step x₀ t₁) g / N - Λ = pexp (iterLaw step x₀ t₁) (fun S => g S / N - Λ) := by
      rw [pexp_sub_const, show (fun S => g S / N) = (fun S => N⁻¹ * g S) from
        funext fun S => div_eq_inv_mul _ _, pexp_const_mul, div_eq_inv_mul]
    rw [h1]
    refine (pexp_abs_le _ _).trans ?_
    refine (pexp_mono _ _ _ hpt).trans ?_
    rw [pexp_add, pexp_const, pexp_const_mul]
  calc |expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ) - (trajR R 7 + trajR R 4)|
      = |expectedSize G / N - Λ| := rfl
    _ ≤ A0 + 30 * P := hfin
    _ ≤ 2 * hubAsRatio R + 4 * δ + 4 * K / N + 30 * (Real.exp (A * T) * Bc / (δ ^ 2 * N)) := by
        rw [hA0def]; linarith
    _ ≤ 2 * hubAsRatio R + 5 * δ := by
        have : 4 * K / N + 30 * (Real.exp (A * T) * Bc / (δ ^ 2 * N)) ≤ δ := hn
        linarith


end FLAsm

open FLAsm in
theorem solution : Tendsto (bombRatio 1 true) atTop (𝓝 rho) := by
  obtain ⟨_, hh, hΛ⟩ := fl_limits
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ R in atTop, 1 < R ∧ hubAsRatio R < ε / 20 ∧
      |trajR R 7 + trajR R 4 - 3 * rho| < ε / 2 := by
    refine (eventually_gt_atTop 1).and ((hh.eventually (gt_mem_nhds (by linarith))).and ?_)
    have := hΛ.eventually (Metric.ball_mem_nhds (3 * rho) (by linarith : (0:ℝ) < ε / 2))
    filter_upwards [this] with R hR
    simpa [Real.dist_eq] using hR
  obtain ⟨R, hR1, hRh, hRΛ⟩ := hev.exists
  have hpos := hubAsRatio_pos R hR1.le
  set δ := min (min (hubAsRatio R / 2) (ε / 20)) 1 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (lt_min (by linarith) (by linarith)) one_pos
  have hδe : δ ≤ hubAsRatio R / 2 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 20 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨n₀, hn₀⟩ := (core R hR1 δ hδ0 hδe hδ1).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  have hc := hn₀ n hn
  have hmn : (matchingNumber (doubleBomb 1 true (n + 1)) : ℝ) = 3 * ((n + 1 : ℕ) : ℝ) := by
    rw [fl_matching_number, sat_one]; push_cast; ring
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hrat : bombRatio 1 true n =
      (expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ)) / 3 := by
    unfold bombRatio expectedRatio
    rw [hmn]; field_simp
  rw [Real.dist_eq, hrat]
  set E := expectedSize (doubleBomb 1 true (n + 1)) / ((n + 1 : ℕ) : ℝ)
  have h1 : |E / 3 - rho| = |(E - (trajR R 7 + trajR R 4)) + (trajR R 7 + trajR R 4 - 3 * rho)| / 3 := by
    rw [show (E - (trajR R 7 + trajR R 4)) + (trajR R 7 + trajR R 4 - 3 * rho) = 3 * (E / 3 - rho) by ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    ring
  rw [h1]
  have h2 := abs_add_le (E - (trajR R 7 + trajR R 4)) (trajR R 7 + trajR R 4 - 3 * rho)
  have : |E - (trajR R 7 + trajR R 4)| ≤ 2 * hubAsRatio R + 5 * δ := hc
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 3)]
  linarith
