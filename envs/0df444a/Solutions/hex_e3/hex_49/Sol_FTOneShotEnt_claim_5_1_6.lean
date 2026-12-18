-- Prove2me | solution 1 for FTOneShotEnt.claim_5_1_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:50.445075+00:00
-- url     : https://prove2.me/submissions/f6adcf14-ba47-42bf-9853-4209b473a28f

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

open FTOneShotEnt

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace C516

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pauliI_eq_zero : (Pauli.I : Pauli) = 0 := rfl

theorem correction_zero (Rj : AdaptiveRect V) : Rj.correction 0 = fun _ => Pauli.I := by
  funext q
  simp only [AdaptiveRect.correction, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  split_ifs <;> rfl

/-- the support of the measurement-flip noise lies on right boundaries of flipped rectangles -/
theorem supp_measFlip {D m : ℕ} (R : Fin m → AdaptiveRect V) (F : Fault D V) (w : Fin D × V)
    (hw : w ∈ (measFlipNoise R F).supp) :
    ∃ j, w.1.val = (R j).t + 1 ∧ w.2 ∈ (R j).Ω₂ ∧ (R j).flipBits F ≠ 0 := by
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  by_contra hcon
  push_neg at hcon
  apply hw
  unfold measFlipNoise
  rw [pauliI_eq_zero]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · rw [hcon j h.1 h.2, correction_zero]; rfl
  · rfl

theorem rb_unique {m : ℕ} {R : Fin m → AdaptiveRect V} (hdisj : PairwiseDisjointAdaptiveRects R)
    {j j' : Fin m} {s : ℕ} {v : V} (h1 : s = (R j).t + 1) (h1' : v ∈ (R j).Ω₂)
    (h2 : s = (R j').t + 1) (h2' : v ∈ (R j').Ω₂) : j = j' := by
  by_contra hne
  apply hdisj j j' hne s v
  refine ⟨⟨by omega, by omega, Finset.mem_union_right _ h1'⟩, ⟨by omega, by omega,
    Finset.mem_union_right _ h2'⟩⟩

theorem flip_ne_zero {D : ℕ} (Rj : AdaptiveRect V) (F : Fault D V) (h : Rj.flipBits F ≠ 0) :
    ∃ q ∈ Rj.Ω₁, ∃ hq : Rj.t - 1 < D, 1 ≤ Rj.t ∧ ((⟨Rj.t - 1, hq⟩ : Fin D), q) ∈ F.supp := by
  obtain ⟨q, hq⟩ := Function.ne_iff.mp h
  simp only [AdaptiveRect.flipBits, Pi.zero_apply] at hq
  split_ifs at hq with hc
  · simp only [Fault.at] at hq
    split_ifs at hq with hD
    · refine ⟨q, hc.1, hD, hc.2, ?_⟩
      simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hI; rw [hI] at hq; exact hq rfl
    · exact absurd rfl hq
  · exact absurd rfl hq

theorem lb_distinct {m : ℕ} {R : Fin m → AdaptiveRect V} (hdisj : PairwiseDisjointAdaptiveRects R)
    {j j' : Fin m} (hne : j ≠ j') {q q' : V} (hq : q ∈ (R j).Ω₁) (hq' : q' ∈ (R j').Ω₁)
    (ht : 1 ≤ (R j).t) (ht' : 1 ≤ (R j').t) (heq : (R j).t - 1 = (R j').t - 1) (hqq : q = q') :
    False := by
  subst hqq
  apply hdisj j j' hne ((R j).t - 1) q
  refine ⟨⟨by omega, by omega, Finset.mem_union_left _ hq⟩, ⟨by omega, by omega,
    Finset.mem_union_left _ hq'⟩⟩

theorem final_ineq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (a b v : ℕ) (hab : b ≤ a * v) :
    x ^ a ≤ (x ^ (1 / (v : ℝ))) ^ b := by
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv
    have : b = 0 := by simpa using hab
    subst this
    simp only [pow_zero]
    exact pow_le_one₀ hx0 hx1
  · rcases eq_or_lt_of_le hx0 with hx | hx
    · subst hx
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        have : b = 0 := by simpa using hab
        subst this; simp
      · rw [zero_pow (by omega)]
        positivity
    · rw [← Real.rpow_natCast (x ^ (1 / (v : ℝ))), ← Real.rpow_mul hx.le, ← Real.rpow_natCast x a]
      apply Real.rpow_le_rpow_of_exponent_ge hx hx1
      have hv' : (0 : ℝ) < v := by exact_mod_cast hv
      rw [one_div_mul_eq_div, div_le_iff₀ hv']
      exact_mod_cast hab

end C516

open C516 in
/-- Claim 5.1.6 (proof of Lemma 5.1.5, arXiv:2604.05870v1, p. 46). -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsCliffordCircuit) {m : ℕ} (R : Fin m → AdaptiveRect V)
    (hdisj : PairwiseDisjointAdaptiveRects R) (hR : ∀ j, (R j).IsFor C ∧ (R j).IsReadOnce C)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) :
    let Umax : ℕ := Finset.univ.sup fun j => (R j).Ω₁.card
    let Vmax : ℕ := Finset.univ.sup fun j => (R j).Ω₂.card
    IsLocalStochastic μ (fun ω => measFlipNoise R (F ω)) (((Umax : ℝ) * p) ^ (1 / (Vmax : ℝ))) := by
  intro Umax Vmax
  refine ⟨by exact (measurable_of_countable (measFlipNoise R)).comp hF.1, fun W => ?_⟩
  show μ {ω | W ⊆ (measFlipNoise R (F ω)).supp} ≤ _
  set J : Finset (Fin m) := Finset.univ.filter
    (fun j => ∃ w ∈ W, w.1.val = (R j).t + 1 ∧ w.2 ∈ (R j).Ω₂) with hJ
  set E : Set Ω := {ω | W ⊆ (measFlipNoise R (F ω)).supp} with hE
  have hU : ∀ j, (R j).Ω₁.card ≤ Umax := fun j => Finset.le_sup (f := fun j => (R j).Ω₁.card)
    (Finset.mem_univ j)
  have hV : ∀ j, (R j).Ω₂.card ≤ Vmax := fun j => Finset.le_sup (f := fun j => (R j).Ω₂.card)
    (Finset.mem_univ j)
  set x : ℝ := (Umax : ℝ) * p with hx
  have hx0 : 0 ≤ x := by positivity
  -- Step 1: on `E`, every rectangle met by `W` has a measurement flip
  have hE1 : ∀ ω ∈ E, ∀ j ∈ J, (R j).flipBits (F ω) ≠ 0 := by
    intro ω hω j hj
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨w, hwW, hw1, hw2⟩ := hj
    obtain ⟨j', hj'1, hj'2, hflip⟩ := supp_measFlip R (F ω) w (hω hwW)
    have : j' = j := rb_unique hdisj hj'1 hj'2 hw1 hw2
    rw [← this]; exact hflip
  -- Step 2: on `E`, `|W| ≤ |J| · Vmax`
  have hE2 : ∀ ω ∈ E, W.card ≤ J.card * Vmax := by
    intro ω hω
    have hsub : W ⊆ J.biUnion
        (fun j => W.filter (fun w => w.1.val = (R j).t + 1 ∧ w.2 ∈ (R j).Ω₂)) := by
      intro w hwW
      obtain ⟨j, hj1, hj2, _⟩ := supp_measFlip R (F ω) w (hω hwW)
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, ?_⟩
      · simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hwW, hj1, hj2⟩
      · rw [Finset.mem_filter]; exact ⟨hwW, hj1, hj2⟩
    calc W.card ≤ (J.biUnion (fun j => W.filter
          (fun w => w.1.val = (R j).t + 1 ∧ w.2 ∈ (R j).Ω₂))).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ J, (W.filter (fun w => w.1.val = (R j).t + 1 ∧ w.2 ∈ (R j).Ω₂)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ J, Vmax := by
          apply Finset.sum_le_sum
          intro j _
          calc (W.filter (fun w => w.1.val = (R j).t + 1 ∧ w.2 ∈ (R j).Ω₂)).card
              ≤ (R j).Ω₂.card := by
                apply Finset.card_le_card_of_injOn (fun w => w.2)
                · intro w hw
                  rw [Finset.coe_filter] at hw
                  exact hw.2.2
                · intro w₁ hw₁ w₂ hw₂ h12
                  rw [Finset.coe_filter] at hw₁ hw₂
                  apply Prod.ext _ h12
                  apply Fin.ext
                  rw [hw₁.2.1, hw₂.2.1]
            _ ≤ Vmax := hV j
      _ = J.card * Vmax := by rw [Finset.sum_const, smul_eq_mul]
  by_cases hx1 : 1 < x
  · -- the bound is at least one
    calc μ E ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal ((x ^ (1 / (Vmax : ℝ))) ^ W.card) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply one_le_pow₀
          exact Real.one_le_rpow hx1.le (by positivity)
  push_neg at hx1
  by_cases hne : E.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
  obtain ⟨ω₀, hω₀⟩ := hne
  -- all left-boundary wires of the rectangles in `J` exist
  have hvalid : ∀ j ∈ J, 1 ≤ (R j).t ∧ (R j).t - 1 < C.depth := by
    intro j hj
    obtain ⟨q, _, hq, ht, _⟩ := flip_ne_zero (R j) (F ω₀) (hE1 ω₀ hω₀ j hj)
    exact ⟨ht, hq⟩
  -- the choices of one flipped left-boundary qubit per rectangle
  set Cs := J.pi (fun j => (R j).Ω₁) with hCs
  let T : ((j : Fin m) → j ∈ J → V) → Finset (Fin C.depth × V) := fun c =>
    Finset.univ.filter (fun w => ∃ j, ∃ hj : j ∈ J, w.1.val + 1 = (R j).t ∧ w.2 = c j hj)
  have hTcard : ∀ c ∈ Cs, J.card ≤ (T c).card := by
    intro c hc
    rw [← Finset.card_attach (s := J)]
    apply Finset.card_le_card_of_injOn
      (fun jj : {j // j ∈ J} => ((⟨(R jj.1).t - 1, (hvalid jj.1 jj.2).2⟩ : Fin C.depth), c jj.1 jj.2))
    · intro jj _
      simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨jj.1, jj.2, by have := (hvalid jj.1 jj.2).1; omega, rfl⟩
    · intro jj₁ _ jj₂ _ h12
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h12
      by_contra hne
      have hne' : jj₁.1 ≠ jj₂.1 := fun h => hne (Subtype.ext h)
      exact lb_distinct hdisj hne' (Finset.mem_pi.mp hc jj₁.1 jj₁.2) (Finset.mem_pi.mp hc jj₂.1 jj₂.2)
        (hvalid jj₁.1 jj₁.2).1 (hvalid jj₂.1 jj₂.2).1 h12.1 h12.2
  have hEsub : E ⊆ ⋃ c ∈ Cs, {ω | T c ⊆ (F ω).supp} := by
    intro ω hω
    have hch : ∀ j (hj : j ∈ J), ∃ q ∈ (R j).Ω₁, ∃ hq : (R j).t - 1 < C.depth,
        1 ≤ (R j).t ∧ ((⟨(R j).t - 1, hq⟩ : Fin C.depth), q) ∈ (F ω).supp :=
      fun j hj => flip_ne_zero (R j) (F ω) (hE1 ω hω j hj)
    choose c hcΩ hcq hct hcs using hch
    rw [Set.mem_iUnion₂]
    refine ⟨c, Finset.mem_pi.mpr hcΩ, ?_⟩
    intro w hw
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨j, hj, hw1, hw2⟩ := hw
    have : w = ((⟨(R j).t - 1, hcq j hj⟩ : Fin C.depth), c j hj) :=
      Prod.ext (Fin.ext (by simp; omega)) hw2
    rw [this]; exact hcs j hj
  have hterm : ∀ c ∈ Cs, μ {ω | T c ⊆ (F ω).supp} ≤ ENNReal.ofReal (p ^ J.card) := by
    intro c hc
    calc μ {ω | T c ⊆ (F ω).supp} ≤ ENNReal.ofReal (p ^ (T c).card) := hF.2 (T c)
      _ ≤ ENNReal.ofReal (p ^ J.card) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hp0 hp1 (hTcard c hc))
  have hCscard : (Cs.card : ℝ) ≤ (Umax : ℝ) ^ J.card := by
    rw [hCs, Finset.card_pi]
    push_cast
    calc (∏ j ∈ J, ((R j).Ω₁.card : ℝ)) ≤ ∏ _j ∈ J, (Umax : ℝ) :=
          Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => by exact_mod_cast hU j)
      _ = (Umax : ℝ) ^ J.card := by rw [Finset.prod_const]
  calc μ E ≤ μ (⋃ c ∈ Cs, {ω | T c ⊆ (F ω).supp}) := measure_mono hEsub
    _ ≤ ∑ c ∈ Cs, μ {ω | T c ⊆ (F ω).supp} := measure_biUnion_finset_le Cs _
    _ ≤ ∑ _c ∈ Cs, ENNReal.ofReal (p ^ J.card) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Cs.card : ℝ) * p ^ J.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (x ^ J.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hx, mul_pow]
        exact mul_le_mul_of_nonneg_right hCscard (by positivity)
    _ ≤ ENNReal.ofReal ((x ^ (1 / (Vmax : ℝ))) ^ W.card) :=
        ENNReal.ofReal_le_ofReal (final_ineq x hx0 hx1 J.card W.card Vmax (hE2 ω₀ hω₀))
