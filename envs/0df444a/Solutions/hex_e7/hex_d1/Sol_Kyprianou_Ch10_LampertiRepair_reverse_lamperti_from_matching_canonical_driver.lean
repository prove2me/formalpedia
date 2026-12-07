-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_lamperti_from_matching_canonical_driver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:48:21.930881+00:00
-- url     : https://prove2.me/submissions/7384e760-a279-4f69-8035-7d866c8f9768

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_1e.hex_ea.Thm_Kyprianou_Ch10_LampertiRepair_same_rational_path_law_couples_right_continuous_paths
import Theorems.hex_0f.hex_4f.Thm_Kyprianou_Ch10_LampertiRepair_levy_driver_and_independent_killing_lift_through_coupling
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω D : Type} [m : MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    (Y : CSBPRaw Ω) (hY : StageDPathwise.HasAlmostSureCadlag Y)
    (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hI : IndependentKilling X ζ) (hE : HasKilledLaplaceExponent X ζ T)
    (hK : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing)
    (V : CSBPRaw D) (hV : StageDPathwise.HasAlmostSureCadlag V)
    (hVL : ∀ x : Time, 0 < x → V.law x = X.law (x : ℝ))
    (hSame : ∀ x : Time, 0 < x →
      (Y.law x).map (fun w (q : ℚ) => Y.process (Real.toNNReal (q : ℝ)) w) =
        (V.law x).map (fun w (q : ℚ) => V.process (Real.toNNReal (q : ℝ)) w))
    (hInverse : ∀ x : Time, 0 < x →
      ∀ᵐ d ∂X.law (x : ℝ), ∀ t : Time,
        Killing.atLifetime X.path
          (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t d =
            lampertiReverse V d t) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (lift : Ω' → Ω) (Z : Levy.PositiveJumpPaths Ω') (kill : Ω' → Mass),
        Measurable lift ∧ Levy.HasLevyLaw Z ∧ IndependentKilling Z kill ∧
        HasKilledLaplaceExponent Z kill T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (Z.law (x : ℝ)) kill T.killing) ∧
        (∀ x : Time, 0 < x → (Z.law (x : ℝ)).map lift = Y.law x) ∧
        (∀ x : Time, 0 < x → ∀ᵐ w ∂Z.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime Z.path
            (Killing.firstLifetime (Levy.firstStrictNegative Z.path) kill) t w =
              lampertiReverse Y (lift w) t) := by
  classical
  have H (x : Time) (hx : 0 < x) : ∃ Q : Measure (Ω × D),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst = Y.law x ∧ Q.map Prod.snd = X.law (x : ℝ) ∧
      ∀ᵐ w ∂Q, ∀ t, Y.process t w.1 = V.process t w.2 := by
    letI := Y.probability x
    letI := V.probability x
    rw [← hVL x hx]
    exact Kyprianou.Ch10.LampertiRepair.same_rational_path_law_couples_right_continuous_paths (Y.law x) (V.law x)
      Y.process V.process Y.measurable_coordinate V.measurable_coordinate (hY.1 x) (hV.1 x) (hSame x hx)
  choose q hq using H
  let Q (x : ℝ) := if hx : 0 < x then q (Real.toNNReal x) (Real.toNNReal_pos.mpr hx)
    else (Y.law 0).prod (X.law x)
  have hQ (x : ℝ) : IsProbabilityMeasure (Q x) := by
    by_cases h : 0 < x
    · simpa only [Q,dif_pos h] using (hq (Real.toNNReal x) (Real.toNNReal_pos.mpr h)).1
    · rw [show Q x = (Y.law 0).prod (X.law x) by simp [Q,h]]
      letI := Y.probability 0
      letI := X.probability x
      infer_instance
  have hP (x : ℝ) : (Q x).map Prod.snd = X.law x := by
    by_cases h : 0 < x
    · simpa only [Q,dif_pos h,Real.coe_toNNReal _ h.le] using
        (hq (Real.toNNReal x) (Real.toNNReal_pos.mpr h)).2.2.1
    · rw [show Q x = (Y.law 0).prod (X.law x) by simp [Q,h]]
      letI := Y.probability 0
      letI := X.probability x
      simp [Measure.map_snd_prod]
  have hpos (x : Time) (hx : 0 < x) := hq x hx
  obtain ⟨Z,hZ,hpath,hZLaw,hZI,hZE,hZK⟩ :=
    Kyprianou.Ch10.LampertiRepair.levy_driver_and_independent_killing_lift_through_coupling X ζ hζ T hX hI hE hK
      Q hQ Prod.snd measurable_snd hP
  refine ⟨Ω × D,inferInstance,Prod.fst,Z,ζ ∘ Prod.snd,measurable_fst,hZLaw,hZI,hZE,hZK,?_,?_⟩
  · intro x hx
    rw [hZ]
    simpa only [Q,dif_pos (NNReal.coe_pos.mpr hx),Real.toNNReal_coe] using (hpos x hx).2.1
  · intro x hx
    rw [hZ]
    have hObs : ∀ᵐ w ∂Q (x : ℝ), ∀ t, Y.process t w.1 = V.process t w.2 := by
      simpa only [Q,dif_pos (NNReal.coe_pos.mpr hx),Real.toNNReal_coe] using (hpos x hx).2.2.2
    have hInv := hInverse x hx
    rw [← hP (x : ℝ)] at hInv
    have hInv' := ae_of_ae_map measurable_snd.aemeasurable hInv
    filter_upwards [hObs,hInv'] with w hw hi
    intro t
    have E : lampertiReverse Y w.1 t = lampertiReverse V w.2 t := by
      have A : Clock.occupation Y.process w.1 = Clock.occupation V.process w.2 := by
        funext s
        simp only [Clock.occupation,hw]
      unfold lampertiReverse
      rw [A]
      simp only [hw]
    rw [E,← hi t]
    unfold Killing.atLifetime Killing.firstLifetime Levy.firstStrictNegative
    simp only [hpath,Function.comp_apply]
