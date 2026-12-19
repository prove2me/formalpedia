-- Prove2me | solution 1 for EntAssistOneWay.Separation.theorem_5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:33:47.249432+00:00
-- url     : https://prove2.me/submissions/fe550379-9281-45bb-bbce-3f22e4980066
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b0.hex_67.Thm_EntAssistOneWay_Separation_theorem_5_3

open scoped BigOperators ComplexOrder MatrixOrder Matrix
open Classical
open BooleanHiddenPartition.LowerBounds
set_option autoImplicit false

open EntAssistOneWay.Separation
noncomputable section

namespace T52

lemma re_trace_nonneg {n : Type} [Fintype n] [DecidableEq n] (E ρ : Matrix n n ℂ)
    (hE : E.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (E * ρ).trace.re := by
  have h0 : (0 : Matrix n n ℂ) ≤ ρ := hρ.nonneg
  have hBh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := by
    have h1 : (CFC.sqrt ρ - 0).IsHermitian := (CFC.sqrt_nonneg ρ).1
    rw [sub_zero] at h1
    exact h1.eq
  have hBB : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ h0
  have hpsd : (CFC.sqrt ρ * E * (CFC.sqrt ρ)ᴴ).PosSemidef :=
    hE.mul_mul_conjTranspose_same (CFC.sqrt ρ)
  have htr : (CFC.sqrt ρ * E * (CFC.sqrt ρ)ᴴ).trace = (E * ρ).trace := by
    rw [hBh, Matrix.trace_mul_comm (CFC.sqrt ρ * E) (CFC.sqrt ρ), ← Matrix.mul_assoc, hBB,
      Matrix.trace_mul_comm]
  have := hpsd.trace_nonneg
  rw [htr] at this
  exact (Complex.le_def.mp this).1

lemma qa_nonneg {X Y : Type} {c : ℕ} (P : QuantumStrategy X Y c) (x : X) (y : Y) :
    0 ≤ quantumAccept P x y :=
  re_trace_nonneg _ _ (P.positive y) (P.density x).1

lemma qa_le_one {X Y : Type} {c : ℕ} (P : QuantumStrategy X Y c) (x : X) (y : Y) :
    quantumAccept P x y ≤ 1 := by
  have := re_trace_nonneg (1 - P.effect y) (P.state x) (P.complement_positive y) (P.density x).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, (P.density x).2] at this
  simp only [Complex.sub_re, Complex.one_re] at this
  unfold quantumAccept
  linarith

lemma qa_integrable {X Y Ω : Type} [MeasurableSpace Ω] {c : ℕ}
    (P : QuantumProtocol X Y Ω c) (x : X) (y : Y) :
    MeasureTheory.Integrable (fun ω => quantumAccept (P.strategy ω) x y) P.seedLaw := by
  have := P.probability
  exact MeasureTheory.Integrable.of_mem_Icc 0 1 (P.measurable_accept x y).aemeasurable
    (Filter.Eventually.of_forall (fun ω => ⟨qa_nonneg _ x y, qa_le_one _ x y⟩))

/-- Averaging over the seed: some seed is at least as good as the randomized protocol. -/
lemma exists_good_seed {X Y Ω : Type} [Fintype X] [Fintype Y] [MeasurableSpace Ω] {c : ℕ}
    (f : X → Y → Bool) (μ : FiniteLaw (X × Y)) (P : QuantumProtocol X Y Ω c) :
    ∃ ω, averageSuccess f μ (randomizedQuantumAccept P) ≤
      averageSuccess f μ (quantumAccept (P.strategy ω)) := by
  have := P.probability
  have hterm : ∀ t : X × Y, MeasureTheory.Integrable (fun ω => μ.mass t *
      (if f t.1 t.2 then quantumAccept (P.strategy ω) t.1 t.2
        else 1 - quantumAccept (P.strategy ω) t.1 t.2)) P.seedLaw := by
    intro t
    refine MeasureTheory.Integrable.const_mul ?_ _
    split_ifs
    · exact qa_integrable P t.1 t.2
    · exact (MeasureTheory.integrable_const 1).sub (qa_integrable P t.1 t.2)
  have hint : MeasureTheory.Integrable
      (fun ω => averageSuccess f μ (quantumAccept (P.strategy ω))) P.seedLaw := by
    unfold averageSuccess
    exact MeasureTheory.integrable_finsetSum _ (fun t _ => hterm t)
  have heq : ∫ ω, averageSuccess f μ (quantumAccept (P.strategy ω)) ∂P.seedLaw =
      averageSuccess f μ (randomizedQuantumAccept P) := by
    unfold averageSuccess
    rw [MeasureTheory.integral_finsetSum _ (fun t _ => hterm t)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [MeasureTheory.integral_const_mul]
    congr 1
    unfold randomizedQuantumAccept
    split_ifs
    · rfl
    · rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) (qa_integrable P t.1 t.2)]
      simp
  obtain ⟨ω, hω⟩ := MeasureTheory.exists_integral_le hint
  exact ⟨ω, heq ▸ hω⟩

lemma success_ge {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (μ : FiniteLaw (X × Y)) (acc : X → Y → ℝ)
    (h : ComputesWithError f acc (1 / 3)) : 2 / 3 ≤ averageSuccess f μ acc := by
  unfold averageSuccess
  calc (2 / 3 : ℝ) = ∑ t, μ.mass t * (2 / 3) := by rw [← Finset.sum_mul, μ.total]; ring
    _ ≤ _ := Finset.sum_le_sum (fun t _ => by
        apply mul_le_mul_of_nonneg_left _ (μ.nonneg t)
        split_ifs with hf
        · have := (h t.1 t.2).1 hf; linarith
        · have := (h t.1 t.2).2 (by simpa using hf); linarith)

instance subsingletonFin0 : Subsingleton (Fin (2 ^ 0)) :=
  ⟨fun i j => Fin.ext (by have := i.isLt; have := j.isLt; simp only [pow_zero] at *; omega)⟩

lemma state_eq_zero_comm {X Y : Type} (S : QuantumStrategy X Y 0) (x x' : X) :
    S.state x = S.state x' := by
  have key : ∀ x : X, ∀ i j : Fin (2 ^ 0), S.state x i j = 1 := by
    intro x i j
    have ht := (S.density x).2
    unfold Matrix.trace at ht
    rw [Fintype.sum_subsingleton _ i] at ht
    rw [Subsingleton.elim j i]
    exact ht
  ext i j
  rw [key x i j, key x' i j]

lemma no_zero_comm (G : Type) [Group G] [Fintype G] (r : ℕ) (ζ : G) (hζ : CentralThree ζ)
    (Ω : Type) [MeasurableSpace Ω] (P : QuantumProtocol (ShiftAlice G r) (ShiftBob G r) Ω 0)
    (h : ComputesWithError (shiftEq r) (randomizedQuantumAccept P) (1 / 3)) : False := by
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have := hζ.2
    rw [h1, orderOf_one] at this
    omega
  let a : ShiftAlice G r := (fun _ => 1, fun _ => 1)
  let a' : ShiftAlice G r := (fun _ => ζ, fun _ => 1)
  let b : ShiftBob G r := (fun _ => 1, 0)
  have hyes : shiftEq r a b = true := by
    unfold shiftEq
    simp [a, b]
  have hno : shiftEq r a' b = false := by
    unfold shiftEq
    simp only [a', b, mul_one, decide_eq_false_iff_not, not_forall]
    exact ⟨0, hζ1⟩
  have heq : randomizedQuantumAccept P a b = randomizedQuantumAccept P a' b := by
    unfold randomizedQuantumAccept quantumAccept
    congr 1
    funext ω
    rw [state_eq_zero_comm (P.strategy ω) a a']
  have h1 := (h a b).1 hyes
  have h2 := (h a' b).2 hno
  rw [heq] at h1
  linarith

lemma key_ineq (r C D p : ℕ) (hD1 : 1 ≤ D) (hC : 1 ≤ C)
    (hp : (p : ℝ) = (2 : ℝ) ^ r / 4096) (hr : (r : ℝ) < (2 : ℝ) ^ r)
    (hC1 : (C : ℝ) < (2 : ℝ) ^ r / 4096) (hC2 : (C : ℝ) < log₂ D / (2 : ℝ) ^ r / 4096) :
    1 / 2 + 2 * (2 : ℝ) ^ ((C : ℝ) / p) * Real.sqrt ((p : ℝ) / (2 : ℝ) ^ r) +
      (2 : ℝ) ^ C * (((2 : ℝ) ^ r - 1) / D) ^ (1 / (p : ℝ)) < 2 / 3 := by
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hppos : (0 : ℝ) < p := by rw [hp]; positivity
  have hC0 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  -- the middle term
  have hpN : (p : ℝ) / (2 : ℝ) ^ r = 1 / 4096 := by rw [hp]; field_simp
  have hsq : Real.sqrt ((p : ℝ) / (2 : ℝ) ^ r) = 1 / 64 := by
    rw [hpN, show (1 : ℝ) / 4096 = (1 / 64) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hCp : (C : ℝ) / p < 1 := by
    rw [div_lt_one hppos, hp]; exact hC1
  have h2 : (2 : ℝ) ^ ((C : ℝ) / p) < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hCp
    simpa using this
  have hterm2 : 2 * (2 : ℝ) ^ ((C : ℝ) / p) * Real.sqrt ((p : ℝ) / (2 : ℝ) ^ r) < 1 / 16 := by
    rw [hsq]; nlinarith
  -- the last term
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hDL : (2 : ℝ) ^ (log₂ D) = D := by
    unfold log₂; exact Real.rpow_logb (by norm_num) (by norm_num) hDpos
  set L : ℝ := log₂ D with hLdef
  have hu : 4096 < L / (2 : ℝ) ^ r := by
    have : (1 : ℝ) < L / (2 : ℝ) ^ r / 4096 := lt_of_le_of_lt hC0 hC2
    have h4 : L / (2 : ℝ) ^ r / 4096 * 4096 = L / (2 : ℝ) ^ r := by field_simp
    nlinarith
  have hrN : (r : ℝ) / (2 : ℝ) ^ r < 1 := (div_lt_one hNpos).mpr hr
  have hexp : ((r : ℝ) - L) / p = 4096 * ((r : ℝ) / (2 : ℝ) ^ r) - 4096 * (L / (2 : ℝ) ^ r) := by
    rw [hp]; field_simp
  have hC2' : (C : ℝ) < (L / (2 : ℝ) ^ r) / 4096 := hC2
  have hexp_le : (C : ℝ) + ((r : ℝ) - L) / p ≤ -4 := by
    rw [hexp]; nlinarith
  have hle1 : ((2 : ℝ) ^ r - 1) / D ≤ (2 : ℝ) ^ ((r : ℝ) - L) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, hDL]
    exact div_le_div_of_nonneg_right (by linarith) hDpos.le
  have hnonneg : 0 ≤ ((2 : ℝ) ^ r - 1) / D := div_nonneg (by linarith) hDpos.le
  have hle2 : (((2 : ℝ) ^ r - 1) / D) ^ (1 / (p : ℝ)) ≤ ((2 : ℝ) ^ ((r : ℝ) - L)) ^ (1 / (p : ℝ)) :=
    Real.rpow_le_rpow hnonneg hle1 (by positivity)
  have heq2 : ((2 : ℝ) ^ ((r : ℝ) - L)) ^ (1 / (p : ℝ)) = (2 : ℝ) ^ (((r : ℝ) - L) / p) := by
    rw [← Real.rpow_mul (by norm_num)]; ring_nf
  have hle3 : (2 : ℝ) ^ C * (((2 : ℝ) ^ r - 1) / D) ^ (1 / (p : ℝ)) ≤
      (2 : ℝ) ^ ((C : ℝ) + ((r : ℝ) - L) / p) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (hle2.trans heq2.le) (by positivity)
  have hle4 : (2 : ℝ) ^ ((C : ℝ) + ((r : ℝ) - L) / p) ≤ (2 : ℝ) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have h16 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  linarith

end T52

/-- Theorem 5.2, p. 25, with a uniform asymptotic threshold in r. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      ∀ r : ℕ, r₀ ≤ r → ∀ (G : Type) [Group G] [Fintype G]
        (D : ℕ), (∃ ζ : G, CentralThree ζ ∧ DimensionGap ζ D) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (C : ℕ)
          (P : QuantumProtocol (ShiftAlice G r) (ShiftBob G r) Ω C),
          ComputesWithError (shiftEq r) (randomizedQuantumAccept P) (1 / 3) →
          c * min ((2 : ℝ) ^ r) (log₂ D / (2 : ℝ) ^ r) ≤ (C : ℝ) := by
  refine ⟨1 / 4096, by norm_num, 13, by norm_num, ?_⟩
  intro r hr G _ _ D ⟨ζ, hζ, hD⟩ Ω _ C P hP
  by_contra hlt
  rw [not_le] at hlt
  have hm1 := min_le_left ((2 : ℝ) ^ r) (log₂ D / (2 : ℝ) ^ r)
  have hm2 := min_le_right ((2 : ℝ) ^ r) (log₂ D / (2 : ℝ) ^ r)
  have hC1 : (C : ℝ) < (2 : ℝ) ^ r / 4096 := by linarith
  have hC2 : (C : ℝ) < log₂ D / (2 : ℝ) ^ r / 4096 := by linarith
  rcases Nat.eq_zero_or_pos C with h0 | hCpos
  · subst h0
    exact T52.no_zero_comm G r ζ hζ Ω P hP
  · obtain ⟨μ, hμ⟩ := EntAssistOneWay.Separation.theorem_5_3 G r (by omega) ζ D hζ hD
    obtain ⟨ω, hω⟩ := T52.exists_good_seed (shiftEq r) μ P
    have h23 := T52.success_ge (shiftEq r) μ _ hP
    have hpe : Even (2 ^ (r - 12)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    have hp2 : 2 ≤ 2 ^ (r - 12) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb := hμ C hCpos (2 ^ (r - 12)) hpe hp2 (P.strategy ω)
    simp only [Real.rpow_eq_pow] at hb
    have hp : ((2 ^ (r - 12) : ℕ) : ℝ) = (2 : ℝ) ^ r / 4096 := by
      have : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 12) * 2 ^ 12 := by
        rw [← pow_add]; congr 1; omega
      rw [this]; push_cast; norm_num
    have hrr : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self
    have := T52.key_ineq r C D (2 ^ (r - 12)) hD.1 hCpos hp hrr hC1 hC2
    linarith

end
