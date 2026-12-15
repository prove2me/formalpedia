-- Prove2me | solution 1 for BSSSampleRobust.Asymptotic.lemma_EC1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:41:14.042249+00:00
-- url     : https://prove2.me/submissions/7f13b996-0446-4fbd-a4ba-efb083d4c2bf

import Mathlib
import Definitions.hex_ff.hex_52.Def_BSSSampleRobust_Asymptotic_Sampling

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BSSSampleRobust.Asymptotic.EC1Aux
open BSSSampleRobust.Asymptotic

lemma lint_completion {E : Type*} [MeasurableSpace E] (Q : Measure E) {F : E → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x : NullMeasurableSpace E Q, F x ∂Q.completion = ∫⁻ x, F x ∂Q := by
  let i : NullMeasurableSpace E Q → E := fun x => x
  have hid : Measurable i := by
    intro s hs; exact hs.nullMeasurableSet
  have hmap : Q.completion.map i = Q := by
    ext s hs
    rw [Measure.map_apply hid hs]; exact Measure.completion_apply Q s
  conv_rhs => rw [← hmap]
  rw [lintegral_map hF hid]

lemma toENNReal_real (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rcases le_or_gt r 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h]; exact EReal.toENNReal_of_nonpos (by exact_mod_cast h)
  · simp [EReal.toENNReal, ENNReal.ofReal]

lemma expect_integrable {E : Type*} [MeasurableSpace E] (Q : Measure E) {g : E → ℝ}
    (hg : Integrable g Q) (hgm : Measurable g) :
    expectation Q (fun z => (g z : EReal)) = ((∫ z, g z ∂Q : ℝ) : EReal) := by
  unfold expectation DupacovaWets.Consistency.expect
  simp only [toENNReal_real, ← EReal.coe_neg]
  erw [lint_completion Q (F := fun z => ENNReal.ofReal (g z)) (by fun_prop),
    lint_completion Q (F := fun z => ENNReal.ofReal (-g z)) (by fun_prop)]
  have h1 : ∫⁻ z, ENNReal.ofReal (g z) ∂Q ≠ ∞ := (hg.lintegral_lt_top).ne
  have h2 : ∫⁻ z, ENNReal.ofReal (-g z) ∂Q ≠ ∞ := (hg.neg.lintegral_lt_top).ne
  rw [if_neg h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  rw [← EReal.coe_ennreal_toReal h1, ← EReal.coe_ennreal_toReal h2]
  rfl


lemma ae_of_concentrated {E : Type*} [MeasurableSpace E] {Z : Set E} {Q : Measure E}
    (hQ : concentrated Z Q) : ∀ᵐ z ∂Q, z ∈ Z := by
  obtain ⟨hP, h1⟩ := hQ
  unfold expectation DupacovaWets.Consistency.expect at h1
  have hneg : ∀ z : NullMeasurableSpace E Q,
      (-(truncated Z (fun _ => (1:ℝ)) z)).toENNReal = 0 := by
    intro z; unfold truncated; split_ifs
    · exact EReal.toENNReal_of_nonpos (by norm_num)
    · simp
  have h0 : ∫⁻ ξ : NullMeasurableSpace E Q, (-truncated Z (fun _ => (1:ℝ)) ξ).toENNReal
      ∂Q.completion = 0 := by simp only [hneg, lintegral_zero]
  rw [h0, EReal.coe_ennreal_zero, sub_zero] at h1
  split_ifs at h1 with hI
  · exact absurd h1 (not_eq_of_beq_eq_false rfl)
  have hL : ∫⁻ z : NullMeasurableSpace E Q, (truncated Z (fun _ => (1:ℝ)) z).toENNReal
      ∂Q.completion = 1 := by exact_mod_cast h1
  obtain ⟨g, hgm, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (μ := Q.completion)
    (fun z : NullMeasurableSpace E Q => (truncated Z (fun _ => (1:ℝ)) z).toENNReal)
  have hg1 : ∀ z, g z ≤ 1 := by
    intro z; refine (hgle z).trans ?_
    show (truncated Z (fun _ => (1:ℝ)) z).toENNReal ≤ 1
    unfold truncated; split_ifs
    · rw [toENNReal_real]; simp
    · simp
  have hgZ : ∀ z, z ∉ Z → g z = 0 := by
    intro z hz; have h := hgle z
    change g z ≤ (truncated Z (fun _ => (1:ℝ)) z).toENNReal at h
    unfold truncated at h; rw [if_neg hz] at h; simpa using h
  have : IsProbabilityMeasure Q.completion := ⟨by
    rw [show (Set.univ : Set (NullMeasurableSpace E Q)) = (Set.univ : Set E) from rfl]
    exact (Measure.completion_apply Q _).trans measure_univ⟩
  have hint : ∫⁻ z, (1 - g z) ∂Q.completion = 0 := by
    rw [lintegral_sub hgm (by rw [← hgeq, hL]; simp) (Filter.Eventually.of_forall hg1)]
    simp [← hgeq, hL]
  rw [lintegral_eq_zero_iff (by fun_prop)] at hint
  have : ∀ᵐ z ∂Q.completion, z ∈ Z := by
    filter_upwards [hint] with z hz
    by_contra hzZ
    have h0 := hgZ z hzZ
    have hz' : 1 - g z = 0 := hz
    rw [h0] at hz'; simp at hz'
  exact this

lemma int_of_expect_le {E : Type*} [MeasurableSpace E] (Q : Measure E) {u : E → ℝ}
    (hu : Measurable u) (hu0 : ∀ z, 0 ≤ u z) {θ : ℝ}
    (h : expectation Q (fun z => (u z : EReal)) ≤ (θ : EReal)) :
    Integrable u Q ∧ ∫ z, u z ∂Q ≤ θ := by
  have hfin : ∫⁻ z, ENNReal.ofReal (u z) ∂Q ≠ ∞ := by
    intro hI
    unfold expectation DupacovaWets.Consistency.expect at h
    simp only [toENNReal_real] at h
    erw [lint_completion Q (F := fun z => ENNReal.ofReal (u z)) (by fun_prop)] at h
    rw [if_pos hI] at h
    exact absurd h (by simp)
  have hI : Integrable u Q := by
    refine ⟨hu.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ z, ‖u z‖ₑ = ENNReal.ofReal (u z) := by
      intro z; rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hu0 z)]
    simp_rw [this]; exact lt_top_iff_ne_top.2 hfin
  refine ⟨hI, ?_⟩
  rw [expect_integrable Q hI hu] at h
  exact_mod_cast h


theorem EC1 (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (f : Vec p (Fin d) → ℝ) (hf : Measurable f)
    (Z : Set (Vec p (Fin d))) (c : Vec p (Fin d)) (hc : c ∈ Z)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 2 * θ₁ ≤ θ₂) :
    momentWorst Z c θ₁ f ≤
      supremum {z | z ∈ Z ∧ ‖z - c‖ ≤ θ₂} f +
      scale (2 * θ₁ / θ₂) (absSup Z f) := by
  set s := supremum {z | z ∈ Z ∧ ‖z - c‖ ≤ θ₂} f with hs
  have hcs : (f c : EReal) ≤ s := by
    unfold s supremum
    exact le_biSup (fun z => (f z : EReal)) (show c ∈ {z | z ∈ Z ∧ ‖z - c‖ ≤ θ₂} by
      simp only [Set.mem_setOf_eq, sub_self, norm_zero]; exact ⟨hc, by linarith⟩)
  have hsbot : s ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hcs
  unfold momentWorst
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hmom => ?_
  have hP : IsProbabilityMeasure Q := hQ.1
  have hZ := ae_of_concentrated hQ
  obtain ⟨hui, hule⟩ := int_of_expect_le Q (u := fun z => ‖z - c‖) (by fun_prop)
    (fun z => norm_nonneg _) hmom
  rcases eq_or_lt_of_le hθ₁ with h0 | hpos
  · -- θ₁ = 0
    subst h0
    have hu0 : ∫ z, ‖z - c‖ ∂Q = 0 :=
      le_antisymm (by simpa using hule) (integral_nonneg fun z => norm_nonneg _)
    rw [integral_eq_zero_iff_of_nonneg (fun z => norm_nonneg _) hui] at hu0
    have hfc : (fun z => f z) =ᵐ[Q] fun _ => f c := by
      filter_upwards [hu0] with z hz
      have : z - c = 0 := norm_eq_zero.1 hz
      rw [sub_eq_zero.1 this]
    have hfi : Integrable f Q := (integrable_const (f c)).congr hfc.symm
    rw [expect_integrable Q hfi hf, integral_congr_ae hfc]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [mul_zero, zero_div, scale, if_true, add_zero]
    exact hcs
  · have hθ₂pos : 0 < θ₂ := by linarith
    have hk : 2 * θ₁ / θ₂ ≠ 0 := by positivity
    by_cases hA : absSup Z f = ⊤
    · simp only [scale, hk, if_false, hA]
      rw [EReal.mul_top_of_pos (by exact_mod_cast (by positivity : (0:ℝ) < 2 * θ₁ / θ₂)),
        EReal.add_top_of_ne_bot hsbot]
      exact le_top
    · have hAc : ∀ z ∈ Z, ((|f z| : ℝ) : EReal) ≤ absSup Z f := by
        intro z hz
        unfold absSup supremum
        exact le_biSup (fun z => ((|f z| : ℝ) : EReal)) hz
      have hAbot : absSup Z f ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hAc c hc)
      set A := (absSup Z f).toReal with hAdef
      have hAeq : absSup Z f = (A : EReal) := (EReal.coe_toReal hA hAbot).symm
      have hfA : ∀ z ∈ Z, |f z| ≤ A := by
        intro z hz; have := hAc z hz; rw [hAeq] at this; exact_mod_cast this
      have hsle : s ≤ (A : EReal) := by
        unfold s supremum
        refine iSup₂_le fun z hz => ?_
        exact_mod_cast (le_abs_self _).trans (hfA z hz.1)
      have hstop : s ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsle
      set s' := s.toReal with hs'
      have hseq : s = (s' : EReal) := (EReal.coe_toReal hstop hsbot).symm
      have hs'A : s' ≤ A := by rw [hseq] at hsle; exact_mod_cast hsle
      have hs'B : -A ≤ s' := by
        have h1 : f c ≤ s' := by rw [hseq] at hcs; exact_mod_cast hcs
        have := hfA c hc
        linarith [neg_abs_le (f c)]
      have hfin : ∀ z ∈ Z, ‖z - c‖ ≤ θ₂ → f z ≤ s' := by
        intro z hz hzc
        have : (f z : EReal) ≤ s := by
          unfold s supremum
          exact le_biSup (fun z => (f z : EReal)) (show z ∈ {z | z ∈ Z ∧ ‖z - c‖ ≤ θ₂} from ⟨hz, hzc⟩)
        rw [hseq] at this; exact_mod_cast this
      set k := 2 * A / θ₂ with hkdef
      have hk0 : 0 ≤ k := by
        have : 0 ≤ A := (abs_nonneg _).trans (hfA c hc)
        positivity
      have hpt : ∀ z ∈ Z, f z ≤ s' + k * ‖z - c‖ := by
        intro z hz
        by_cases hzc : ‖z - c‖ ≤ θ₂
        · have := hfin z hz hzc
          have : 0 ≤ k * ‖z - c‖ := mul_nonneg hk0 (norm_nonneg _)
          linarith
        · push_neg at hzc
          have h1 : f z ≤ A := (le_abs_self _).trans (hfA z hz)
          have h2 : 2 * A ≤ k * ‖z - c‖ := by
            rw [hkdef, div_mul_eq_mul_div, le_div_iff₀ hθ₂pos]
            have : 0 ≤ A := (abs_nonneg _).trans (hfA c hc)
            nlinarith
          linarith
      have hfi : Integrable f Q := by
        refine Integrable.of_bound hf.aestronglyMeasurable A ?_
        filter_upwards [hZ] with z hz
        rw [Real.norm_eq_abs]; exact hfA z hz
      rw [expect_integrable Q hfi hf]
      have hint : ∫ z, f z ∂Q ≤ s' + k * θ₁ := by
        calc ∫ z, f z ∂Q ≤ ∫ z, (s' + k * ‖z - c‖) ∂Q := by
              refine integral_mono_ae hfi ((integrable_const _).add (hui.const_mul k)) ?_
              filter_upwards [hZ] with z hz using hpt z hz
          _ = s' + k * ∫ z, ‖z - c‖ ∂Q := by
              rw [integral_add (integrable_const _) (hui.const_mul k), integral_const,
                integral_const_mul]; simp
          _ ≤ s' + k * θ₁ := by gcongr
      have hkθ : k * θ₁ = 2 * θ₁ / θ₂ * A := by rw [hkdef]; field_simp
      simp only [scale, hk, if_false]
      rw [hseq, hAeq, ← EReal.coe_mul, ← EReal.coe_add]
      exact_mod_cast (hint.trans (le_of_eq (by rw [hkθ])))

end BSSSampleRobust.Asymptotic.EC1Aux

open BSSSampleRobust.Asymptotic

theorem solution (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (f : Vec p (Fin d) → ℝ) (hf : Measurable f)
    (Z : Set (Vec p (Fin d))) (c : Vec p (Fin d)) (hc : c ∈ Z)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 2 * θ₁ ≤ θ₂) :
    momentWorst Z c θ₁ f ≤
      supremum {z | z ∈ Z ∧ ‖z - c‖ ≤ θ₂} f +
      scale (2 * θ₁ / θ₂) (absSup Z f) :=
  BSSSampleRobust.Asymptotic.EC1Aux.EC1 p d hd f hf Z c hc θ₁ θ₂ hθ₁ hθ₂
