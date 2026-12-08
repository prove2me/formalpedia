-- Prove2me | solution 1 for Kyprianou.Ch10.Lamperti.forward_construction_measurable_kill
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T05:25:45.942144+00:00
-- url     : https://prove2.me/submissions/c8277509-01f5-40db-8062-9bfa5b8caf72

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_8c.Thm_Kyprianou_Ch10_LampertiMeas_lampertiForward_coordinate_measurable
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 8000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- ROUND 1 DRAFT (unverified — box load 6.4, no local check yet; server fallback
per precedent). Proof of the Lane 6 construction twin: the forward Lamperti
construction under the repaired hypothesis set (forward hypotheses + Measurable
kill). The witness is Y := ⟨lampertiForward, X.law, X.probability, L4,
starts_at⟩; law agreement and the a.e. path identity are definitional. The
only real work is `starts_at`, which needs the inverse clock at 0 to be 0
a.s., kill > 0 a.s. (H4 at t = 0 for x > 0; H3 at (0,0,0) for x = 0), and
τ > 0 a.s. for x > 0. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω)
        (kill : Ω → Mass)
        (T : Mechanism.Parameters),
        Levy.HasLevyLaw X →
        IndependentKilling X kill →
        HasKilledLaplaceExponent X kill T →
        (∀ x : Time, 0 < x →
          Killing.HasExponentialKilling
            (X.law (x : ℝ)) kill T.killing) →
        Measurable kill →
        ∃ Y : CSBPRaw Ω,
          (∀ x : Time, 0 < x → Y.law x = X.law (x : ℝ)) ∧
          (∀ x : Time, 0 < x →
            (∀ᵐ ω ∂ X.law (x : ℝ),
              ∀ t : Time,
                Y.process t ω = lampertiForward X kill ω t)) := by
  intro Ω m X kill T hX hInd hLap hExp hk
  classical
  -- Step 1: the inverse clock at 0 is 0 whenever the path starts at x.
  -- Right-continuity at 0 bounds the path above on [0, δ), hence the
  -- reciprocal clock is strictly positive on (0, δ), hence its right
  -- generalised inverse at 0 is 0.
  have hθ0 : ∀ (ω : Ω) (x : Time), X.path 0 ω = (x : ℝ) →
      Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass) = 0 := by
    intro ω x hx0
    have hrc := hX.1 ω 0
    rw [hx0] at hrc
    rw [Metric.tendsto_nhdsWithin_nhds] at hrc
    obtain ⟨δ, hδ, hδx⟩ := hrc 1 one_pos
    have hApos : ∀ t : Time, 0 < t → (t : ℝ) < δ →
        0 < Clock.reciprocal X.path ω t := by
      intro t ht htδ
      have hbound : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) (t : ℝ) →
          ENNReal.ofReal (1 / ((x : ℝ) + 1)) ≤
            Clock.positiveReciprocal (X.path (Real.toNNReal s) ω) := by
        intro s hs
        have hs0 : (0 : ℝ) ≤ s := hs.1
        have hsδ : s < δ := lt_of_le_of_lt hs.2 htδ
        have hlt : dist (X.path (Real.toNNReal s) ω) (x : ℝ) < 1 := by
          apply hδx (Set.mem_Ici.mpr zero_le)
          rw [NNReal.dist_eq, Real.coe_toNNReal s hs0, NNReal.coe_zero,
            sub_zero, abs_of_nonneg hs0]
          exact hsδ
        have hXlt : X.path (Real.toNNReal s) ω < (x : ℝ) + 1 := by
          have h2 := (abs_lt.mp hlt).2
          linarith
        show ENNReal.ofReal (1 / ((x : ℝ) + 1)) ≤
          Clock.positiveReciprocal (X.path (Real.toNNReal s) ω)
        unfold Clock.positiveReciprocal
        by_cases hpos : 0 < X.path (Real.toNNReal s) ω
        · rw [if_pos hpos]
          apply ENNReal.ofReal_le_ofReal
          rw [← one_div]
          exact one_div_le_one_div_of_le hpos (le_of_lt hXlt)
        · rw [if_neg hpos]
          exact le_top
      have hconst : (∫⁻ _ in Set.Icc (0 : ℝ) (t : ℝ),
            ENNReal.ofReal (1 / ((x : ℝ) + 1)) ∂volume)
          = ENNReal.ofReal (1 / ((x : ℝ) + 1)) * ENNReal.ofReal (t : ℝ) := by
        rw [MeasureTheory.setLIntegral_const, Real.volume_Icc]
        simp
      have hmono : (∫⁻ _ in Set.Icc (0 : ℝ) (t : ℝ),
            ENNReal.ofReal (1 / ((x : ℝ) + 1)) ∂volume)
          ≤ Clock.reciprocal X.path ω t := by
        show (∫⁻ _ in Set.Icc (0 : ℝ) (t : ℝ),
              ENNReal.ofReal (1 / ((x : ℝ) + 1)) ∂volume)
            ≤ ∫⁻ s in Set.Icc (0 : ℝ) (t : ℝ),
              Clock.positiveReciprocal (X.path (Real.toNNReal s) ω) ∂volume
        apply MeasureTheory.lintegral_mono_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
        exact hbound s hs
      rw [hconst] at hmono
      have hpos1 : (0 : ℝ) < 1 / ((x : ℝ) + 1) := by positivity
      have hpost : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hprod : 0 < ENNReal.ofReal (1 / ((x : ℝ) + 1)) *
          ENNReal.ofReal (t : ℝ) := by
        rw [← ENNReal.ofReal_mul (le_of_lt hpos1)]
        exact ENNReal.ofReal_pos.mpr (mul_pos hpos1 hpost)
      exact lt_of_lt_of_le hprod hmono
    -- The interval (0, ofReal (δ/2)) lies in the sInf set, so the sInf is 0.
    set D : Mass := ENNReal.ofReal (δ / 2) with hDdef
    have hDpos : (0 : Mass) < D := ENNReal.ofReal_pos.mpr (by linarith)
    have hDtop : D ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsub : Set.Ioo (0 : Mass) D ⊆
        {t : Mass | t ≠ ⊤ ∧ ((0 : Time) : Mass) <
          Clock.reciprocal X.path ω t.toNNReal} := by
      intro u hu
      obtain ⟨hu0, huD⟩ := hu
      have hu_top : u ≠ ⊤ := ne_of_lt (lt_of_lt_of_le huD le_top)
      refine ⟨hu_top, ?_⟩
      have hu_real : (0 : ℝ) < u.toReal ∧ u.toReal < δ / 2 := by
        constructor
        · exact (ENNReal.toReal_pos_iff).mpr ⟨hu0, lt_top_iff_ne_top.mpr hu_top⟩
        · have h1 : u.toReal < D.toReal :=
            (ENNReal.toReal_lt_toReal hu_top hDtop).mpr huD
          rwa [hDdef, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ δ / 2)] at h1
      have hpos := hApos u.toNNReal
        (by
          have h0r : (0 : ℝ) < (u.toNNReal : ℝ) := by
            rw [ENNReal.coe_toNNReal_eq_toReal]
            exact hu_real.1
          exact_mod_cast h0r)
        (by
          show (u.toNNReal : ℝ) < δ
          rw [ENNReal.coe_toNNReal_eq_toReal]
          linarith [hu_real.2])
      exact hpos
    have hinv : Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass)
        = sInf {t : Mass | t ≠ ⊤ ∧ ((0 : Time) : Mass) <
            Clock.reciprocal X.path ω t.toNNReal} := rfl
    rw [hinv]
    apply le_antisymm _ bot_le
    calc sInf {t : Mass | t ≠ ⊤ ∧ ((0 : Time) : Mass) <
            Clock.reciprocal X.path ω t.toNNReal}
        ≤ sInf (Set.Ioo (0 : Mass) D) :=
          csInf_le_csInf' (Set.nonempty_Ioo.mpr hDpos) hsub
      _ = 0 := csInf_Ioo hDpos
  -- Step 2: the first strict negative passage is positive when x > 0.
  have htau : ∀ (ω : Ω) (x : Time), 0 < (x : ℝ) → X.path 0 ω = (x : ℝ) →
      0 < Levy.firstStrictNegative X.path ω := by
    intro ω x hx hx0
    have hrc := hX.1 ω 0
    rw [hx0] at hrc
    rw [Metric.tendsto_nhdsWithin_nhds] at hrc
    obtain ⟨δ, hδ, hδx⟩ := hrc ((x : ℝ) / 2) (by positivity)
    have hle : ENNReal.ofReal δ ≤ Levy.firstStrictNegative X.path ω := by
      unfold Levy.firstStrictNegative
      by_cases hne : {t : Mass | t ≠ ⊤ ∧ X.path t.toNNReal ω < 0}.Nonempty
      · apply (le_csInf_iff'' hne).mpr
        intro b hb
        by_contra hlt
        push_neg at hlt
        have hbtop : b ≠ ⊤ := hb.1
        have hb_real : (b.toNNReal : ℝ) < δ := by
          have h1 : b.toReal < (ENNReal.ofReal δ).toReal :=
            (ENNReal.toReal_lt_toReal hbtop ENNReal.ofReal_ne_top).mpr hlt
          rw [ENNReal.toReal_ofReal (le_of_lt hδ)] at h1
          rwa [ENNReal.coe_toNNReal_eq_toReal]
        have hdist : dist (X.path b.toNNReal ω) (x : ℝ) < (x : ℝ) / 2 := by
          apply hδx (Set.mem_Ici.mpr zero_le)
          rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero,
            abs_of_nonneg (NNReal.coe_nonneg _)]
          show b.toReal < δ
          exact hb_real
        have hgt : (x : ℝ) / 2 < X.path b.toNNReal ω := by
          have h2 := (abs_lt.mp hdist).1
          linarith
        have hpos : (0 : ℝ) < X.path b.toNNReal ω := lt_trans (by linarith) hgt
        linarith [hb.2]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact le_sInf (fun b hb => absurd hb (Set.notMem_empty b))
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hle
  -- Step 3: kill > 0 almost surely under every law.
  -- For x > 0 this is H4 at t = 0; for x = 0 it is H3 at (0, 0, 0).
  have hkillpos : ∀ x : Time, (X.law (x : ℝ)) {ω | 0 < kill ω} = 1 := by
    intro x
    by_cases hx : 0 < x
    · have h0 := hExp x hx 0
      simpa using h0
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) zero_le
      subst hx0
      have h3 := hLap (0 : ℝ) 0 0
      have hmeas : MeasurableSet {ω | ((0 : Time) : Mass) < kill ω} := by
        show MeasurableSet (kill ⁻¹' Set.Ioi ((0 : Time) : Mass))
        exact hk measurableSet_Ioi
      have hLHS : (∫⁻ ω, (if ((0 : Time) : Mass) < kill ω then
            ENNReal.ofReal (Real.exp (-((0 : Time) *
              (X.path (0 : Time) ω - (0 : ℝ))))) else (0 : Mass))
            ∂ X.law (0 : ℝ))
          = (X.law (0 : ℝ)) {ω | ((0 : Time) : Mass) < kill ω} := by
        have hfun : (fun ω => if ((0 : Time) : Mass) < kill ω then
              ENNReal.ofReal (Real.exp (-((0 : Time) *
                (X.path (0 : Time) ω - (0 : ℝ))))) else (0 : Mass))
            = Set.indicator {ω | ((0 : Time) : Mass) < kill ω} 1 := by
          funext ω
          by_cases h : ((0 : Time) : Mass) < kill ω
          · rw [if_pos h,
              Set.indicator_of_mem (s := {ω | ((0 : Time) : Mass) < kill ω}) h
                (1 : Ω → Mass)]
            simp
          · rw [if_neg h,
              Set.indicator_of_notMem (s := {ω | ((0 : Time) : Mass) < kill ω}) h
                (1 : Ω → Mass)]
        rw [hfun, MeasureTheory.lintegral_indicator_one hmeas]
      have hRHS : ENNReal.ofReal (Real.exp (((0 : Time) : ℝ) *
          Mechanism.psi T (0 : Time))) = 1 := by simp
      rw [hLHS, hRHS] at h3
      exact h3
  -- Step 4: starts_at. The good set has measure 1; on it lampertiForward at
  -- time 0 equals x.
  have hstarts : ∀ x : Time,
      (X.law (x : ℝ)) {ω | lampertiForward X kill ω 0 = (x : Mass)} = 1 := by
    intro x
    by_cases hx : 0 < x
    · -- x > 0: good = {kill > 0} ∩ {τ > 0} ∩ {X_0 = x}.
      haveI : IsProbabilityMeasure (X.law (x : ℝ)) := X.probability (x : ℝ)
      have hmeas_kill : MeasurableSet {ω | 0 < kill ω} :=
        hk measurableSet_Ioi
      have hmeas_tau : MeasurableSet {ω | 0 < Levy.firstStrictNegative X.path ω} :=
        (Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX)
          measurableSet_Ioi
      have hmeas_init : MeasurableSet {ω | X.path 0 ω = (x : ℝ)} :=
        (X.coordinate_measurable 0) (measurableSet_singleton _)
      have hae_kill : ∀ᵐ ω ∂ X.law (x : ℝ), 0 < kill ω := by
        rw [MeasureTheory.ae_iff]
        have h := (MeasureTheory.prob_compl_eq_zero_iff hmeas_kill).mpr (hkillpos x)
        exact h
      have hae_tau : ∀ᵐ ω ∂ X.law (x : ℝ),
          0 < Levy.firstStrictNegative X.path ω := by
        rw [MeasureTheory.ae_iff]
        have hsub : {ω | X.path 0 ω = (x : ℝ)} ⊆
            {ω | 0 < Levy.firstStrictNegative X.path ω} := by
          intro ω hω
          exact htau ω x (by exact_mod_cast hx) hω
        have h1 : (X.law (x : ℝ)) {ω | X.path 0 ω = (x : ℝ)} = 1 := X.initial _
        have h2 : (X.law (x : ℝ)) {ω | 0 < Levy.firstStrictNegative X.path ω} = 1 := by
          have hmono := MeasureTheory.measure_mono (μ := X.law (x : ℝ)) hsub
          rw [h1] at hmono
          have hle1 : (X.law (x : ℝ))
              {ω | 0 < Levy.firstStrictNegative X.path ω} ≤ 1 := by
            have hleu := MeasureTheory.measure_mono (μ := X.law (x : ℝ))
              (Set.subset_univ {ω | 0 < Levy.firstStrictNegative X.path ω})
            rw [MeasureTheory.measure_univ] at hleu
            exact hleu
          exact le_antisymm hle1 hmono
        have h := (MeasureTheory.prob_compl_eq_zero_iff hmeas_tau).mpr h2
        exact h
      have hae_init : ∀ᵐ ω ∂ X.law (x : ℝ), X.path 0 ω = (x : ℝ) := by
        rw [MeasureTheory.ae_iff]
        have h := (MeasureTheory.prob_compl_eq_zero_iff hmeas_init).mpr (X.initial _)
        exact h
      have hae : ∀ᵐ ω ∂ X.law (x : ℝ),
          lampertiForward X kill ω 0 = (x : Mass) := by
        filter_upwards [hae_kill, hae_tau, hae_init] with ω hkill hτ hx0
        have hθ := hθ0 ω x hx0
        show (if kill ω ≠ ⊤ ∧ kill ω ≤
                Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass)
              then (⊤ : Mass)
              else if Levy.firstStrictNegative X.path ω ≠ ⊤ ∧
                  Levy.firstStrictNegative X.path ω ≤
                    Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass)
                then (0 : Mass)
                else if Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass)
                    = ⊤
                  then (⊤ : Mass)
                  else ENNReal.ofReal (X.path
                    (Clock.inverse (Clock.reciprocal X.path ω)
                      ((0 : Time) : Mass)).toNNReal ω))
            = (x : Mass)
        rw [hθ]
        rw [if_neg (fun h => absurd h.2 (not_le_of_gt hkill))]
        rw [if_neg (fun h => absurd h.2 (not_le_of_gt hτ))]
        rw [if_neg (by simp : ¬ ((0 : Mass) = ⊤))]
        simp only [ENNReal.toNNReal_zero]
        rw [hx0]
        exact ENNReal.ofReal_coe_nnreal
      -- From the a.e. statement to measure 1.
      have hSc : (X.law (x : ℝ))
          {ω | lampertiForward X kill ω 0 = (x : Mass)}ᶜ = 0 := by
        have h := (MeasureTheory.ae_iff).mp hae
        exact h
      have hmeas_S : MeasurableSet
          {ω | lampertiForward X kill ω 0 = (x : Mass)} := by
        have hY : Measurable (fun ω => lampertiForward X kill ω 0) :=
          Kyprianou.Ch10.LampertiMeas.lampertiForward_coordinate_measurable
            X kill hX hk 0
        exact hY (measurableSet_singleton _)
      exact (MeasureTheory.prob_compl_eq_zero_iff hmeas_S).mp hSc
    · -- x = 0: good = {kill > 0} ∩ {X_0 = 0}; the τ-branch gives 0 anyway.
      have hx0 : x = 0 := le_antisymm (not_lt.mp hx) zero_le
      subst hx0
      haveI : IsProbabilityMeasure (X.law ((0 : Time) : ℝ)) :=
        X.probability ((0 : Time) : ℝ)
      haveI : IsProbabilityMeasure (X.law (0 : ℝ)) := X.probability 0
      have hmeas_kill : MeasurableSet {ω | 0 < kill ω} :=
        hk measurableSet_Ioi
      have hmeas_init : MeasurableSet {ω | X.path 0 ω = (0 : ℝ)} :=
        (X.coordinate_measurable 0) (measurableSet_singleton _)
      have hae_kill : ∀ᵐ ω ∂ X.law (0 : ℝ), 0 < kill ω := by
        rw [MeasureTheory.ae_iff]
        have h := (MeasureTheory.prob_compl_eq_zero_iff hmeas_kill).mpr (hkillpos 0)
        exact h
      have hae_init : ∀ᵐ ω ∂ X.law (0 : ℝ), X.path 0 ω = (0 : ℝ) := by
        rw [MeasureTheory.ae_iff]
        have h := (MeasureTheory.prob_compl_eq_zero_iff hmeas_init).mpr (X.initial _)
        exact h
      have hae : ∀ᵐ ω ∂ X.law (0 : ℝ),
          lampertiForward X kill ω 0 = ((0 : Time) : Mass) := by
        filter_upwards [hae_kill, hae_init] with ω hkill hx0
        have hθ := hθ0 ω 0 hx0
        show (if kill ω ≠ ⊤ ∧ kill ω ≤
                Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass)
              then (⊤ : Mass)
              else if Levy.firstStrictNegative X.path ω ≠ ⊤ ∧
                  Levy.firstStrictNegative X.path ω ≤
                    Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass)
                then (0 : Mass)
                else if Clock.inverse (Clock.reciprocal X.path ω) ((0 : Time) : Mass)
                    = ⊤
                  then (⊤ : Mass)
                  else ENNReal.ofReal (X.path
                    (Clock.inverse (Clock.reciprocal X.path ω)
                      ((0 : Time) : Mass)).toNNReal ω))
            = ((0 : Time) : Mass)
        rw [hθ]
        rw [if_neg (fun h => absurd h.2 (not_le_of_gt hkill))]
        by_cases hτ : Levy.firstStrictNegative X.path ω ≠ ⊤ ∧
            Levy.firstStrictNegative X.path ω ≤ (0 : Mass)
        · rw [if_pos hτ]
          rfl
        · rw [if_neg hτ]
          rw [if_neg (by simp : ¬ ((0 : Mass) = ⊤))]
          simp only [ENNReal.toNNReal_zero]
          rw [hx0]
          simp
      have hSc : (X.law (0 : ℝ))
          {ω | lampertiForward X kill ω 0 = ((0 : Time) : Mass)}ᶜ = 0 := by
        have h := (MeasureTheory.ae_iff).mp hae
        exact h
      have hmeas_S : MeasurableSet
          {ω | lampertiForward X kill ω 0 = ((0 : Time) : Mass)} := by
        have hY : Measurable (fun ω => lampertiForward X kill ω 0) :=
          Kyprianou.Ch10.LampertiMeas.lampertiForward_coordinate_measurable
            X kill hX hk 0
        exact hY (measurableSet_singleton _)
      have h1 := (MeasureTheory.prob_compl_eq_zero_iff hmeas_S).mp hSc
      -- ((0 : Time) : Mass) is (0 : Mass); the goal is stated with (x : Mass)
      -- after subst, i.e. ((0 : Time) : Mass). Convert by defeq.
      exact h1
  -- Assembly: Y := ⟨lampertiForward, X.law, X.probability, L4, starts_at⟩.
  refine ⟨{ process := fun t ω => lampertiForward X kill ω t,
            law := fun x => X.law (x : ℝ),
            probability := fun x => X.probability (x : ℝ),
            measurable_coordinate := fun t =>
              Kyprianou.Ch10.LampertiMeas.lampertiForward_coordinate_measurable
                X kill hX hk t,
            starts_at := hstarts }, ?_, ?_⟩
  · intro x hx
    rfl
  · intro x hx
    exact Filter.Eventually.of_forall (fun ω t => rfl)
