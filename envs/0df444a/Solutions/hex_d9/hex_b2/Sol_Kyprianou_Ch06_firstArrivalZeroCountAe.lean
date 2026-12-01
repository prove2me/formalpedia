-- Prove2me | solution 1 for Kyprianou.Ch06.firstArrivalZeroCountAe
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T02:01:44.462015+00:00
-- url     : https://prove2.me/submissions/aa5bcbbd-3c66-41de-b891-bd642a6ff092

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N)
    (A : Set E) (hA : MeasurableSet A) (hFA : n A < ⊤)
    (t : NNReal) :
    ∀ᵐ omega ∂P, ((t : WithTop NNReal) <
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N omega u A})) ↔ N omega t A = 0 := by
  classical
  set c : NNReal := (n A).toNNReal with hc
  set h : ℕ → NNReal := fun k => 1 / ((k : NNReal) + 1) with hh
  have hh0 : ∀ k, 0 < h k := fun k => by simp only [hh]; positivity
  have hNm : ∀ s : NNReal, Measurable (fun ω => N ω s A) := fun s => hPPP.1 s A hA
  -- probability of no arrival in (t, t + h k]
  have hzero : ∀ k, P {ω | N ω (t + h k) A - N ω t A = 0} =
      ENNReal.ofReal (Real.exp (-((h k * c : NNReal) : ℝ))) := by
    intro k
    have := hPPP.2.2 1 (fun _ => t) (fun _ => t + h k) (fun _ => A) (fun _ => 0)
      (fun _ => ⟨le_self_add, hA, hFA⟩) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    simp only [Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      add_tsub_cancel_left] at this
    rw [this, ProbabilityTheory.poissonMeasure_singleton, ← hc]
    simp
  set B : ℕ → Set Omega := fun k => {ω | N ω (t + h k) A - N ω t A ≠ 0} with hB
  have hEm : ∀ k, MeasurableSet {ω | N ω (t + h k) A - N ω t A = 0} := fun k =>
    ((hNm (t + h k)).sub (hNm t)) (measurableSet_singleton 0)
  have hPB : ∀ k, P (B k) = 1 - ENNReal.ofReal (Real.exp (-((h k * c : NNReal) : ℝ))) := by
    intro k
    have hc' : B k = {ω | N ω (t + h k) A - N ω t A = 0}ᶜ := by ext ω; simp [hB]
    rw [hc', prob_compl_eq_one_sub (hEm k), hzero k]
  have hlim : Tendsto (fun k => 1 - ENNReal.ofReal (Real.exp (-((h k * c : NNReal) : ℝ))))
      atTop (𝓝 (1 - ENNReal.ofReal (Real.exp (-0)))) := by
    apply ENNReal.Tendsto.sub tendsto_const_nhds _ (Or.inl ENNReal.one_ne_top)
    apply ENNReal.tendsto_ofReal
    apply (Real.continuous_exp.tendsto _).comp
    apply Tendsto.neg
    have : Tendsto (fun k : ℕ => ((h k * c : NNReal) : ℝ)) atTop (𝓝 (0 * (c : ℝ))) := by
      simp only [hh, NNReal.coe_mul, one_div, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _ |>.congr (fun k => by simp [one_div])
    simpa using this
  rw [neg_zero, Real.exp_zero, ENNReal.ofReal_one, tsub_self] at hlim
  have hInter : P (⋂ k, B k) = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' hlim
    intro k
    rw [← hPB k]
    exact measure_mono (iInter_subset _ k)
  have hev : ∀ᵐ ω ∂P, ∃ k, N ω (t + h k) A - N ω t A = 0 := by
    rw [ae_iff]
    convert hInter using 2
    ext ω; simp [hB]
  filter_upwards [hPPP.2.1, hev] with ω hω hk
  obtain ⟨h0, -, hmono⟩ := hω
  constructor
  · intro hlt
    by_contra hne
    have hpos : 0 < N ω t A := Nat.pos_of_ne_zero hne
    rcases eq_or_lt_of_le (zero_le (a := t)) with ht | ht
    · rw [← ht, h0 A] at hpos; exact lt_irrefl _ hpos
    · have : sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
          {u : NNReal | 0 < u ∧ 0 < N ω u A}) ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ⟨ht, hpos⟩, rfl⟩
      exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
  · intro hzt
    obtain ⟨k, hk⟩ := hk
    have hNk : N ω (t + h k) A = 0 := by rw [hzt] at hk; simpa using hk
    have hge : ((t + h k : NNReal) : WithTop NNReal) ≤ sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N ω u A}) := by
      apply le_sInf
      rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
      rw [WithTop.coe_le_coe]
      by_contra hlt
      push_neg at hlt
      have := hmono A hlt.le
      simp only at this
      rw [hNk] at this
      omega
    refine lt_of_lt_of_le ?_ hge
    rw [WithTop.coe_lt_coe]
    exact lt_add_of_pos_right t (hh0 k)
