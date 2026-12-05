-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.monotoneLevySupremumOccupationAtZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:58:58.031963+00:00
-- url     : https://prove2.me/submissions/dd5c978d-4a13-4d7b-8be8-9daed359accc

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hmon : ∀ᵐ ω ∂P, Monotone (fun t => X t ω))
    (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hxa : x < a)
    (hLap : (∫ ω, discountedAt 0 (tauPlus X x ω) ∂P) = 1) :
    ∃ U : Measure ℝ, IsSupremumReflectedPotential P X 0 x a U ∧ U {0} = ⊤ ∧
      ∀ B : Set ℝ, MeasurableSet B →
        Measurable (fun t : ℝ≥0 => P {ω | (t : WithTop ℝ≥0) <
          reflectedSupExit X x a ω ∧ reflectAtSup X x t ω ∈ B}) := by
  obtain ⟨Y,_,hYm,hYc,hEq⟩ := Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P X hX
  let d := TopologicalSpace.denseSeq ℝ≥0
  obtain ⟨R,hRm,hR⟩ := borelRightContinuousEvaluationFromDenseSamplesV1 d
    (TopologicalSpace.denseRange_denseSeq _)
  let V (p : ℝ≥0 × Ω) := R (p.1, fun k => Y (d k) p.2)
  have hVm : Measurable V := hRm.comp (measurable_fst.prodMk
    ((measurable_pi_lambda _ fun k => hYm (d k)).comp measurable_snd))
  let F (p : ℝ≥0 × Ω) := max (x - V p) 0
  have hFm : Measurable F := (measurable_const.sub hVm).max measurable_const
  have hpaths : ∀ᵐ ω ∂P, reflectedSupExit X x a ω = ⊤ ∧
      ∀ t : ℝ≥0, reflectAtSup X x t ω = F (t,ω) := by
    filter_upwards [hmon,hEq] with ω hω he
    have h0 (t : ℝ≥0) : 0 ≤ X t ω := by
      have hz : X 0 ω = 0 := congrFun hX.start_zero ω
      exact hz ▸ hω (show (0:ℝ≥0) ≤ t from zero_le)
    have hSup (t : ℝ≥0) : runningSup X t ω = X t ω := by
      let A : Set ℝ := {z | ∃ s : ℝ≥0, s ≤ t ∧ z = X s ω}
      have hm : X t ω ∈ A := ⟨t,le_rfl,rfl⟩
      have hU : X t ω ∈ upperBounds A := by
        rintro z ⟨s,hs,rfl⟩
        exact hω hs
      change sSup A = X t ω
      exact le_antisymm (csSup_le ⟨_,hm⟩ hU) (le_csSup ⟨_,hU⟩ hm)
    have hId (t : ℝ≥0) : reflectAtSup X x t ω = max (x-X t ω) 0 := by
      rw [reflectAtSup,hSup, ← max_sub_sub_right,sub_self]
    refine ⟨?_,?_⟩
    · unfold reflectedSupExit tauPlus
      apply top_unique
      apply le_sInf
      rintro z ⟨t,_,rfl,hn⟩
      rw [hId] at hn
      have hle : max (x-X t ω) 0 ≤ x := max_le_iff.mpr ⟨sub_le_self _ (h0 t),hx⟩
      exact (hn.not_ge (hle.trans hxa.le)).elim
    · intro t
      have hV : V (t,ω) = X t ω := (hR _ (fun s => (hYc ω s).1) t).trans (he t)
      rw [hId,show F (t,ω) = max (x - V (t,ω)) 0 from rfl,hV]
  haveI : SFinite positiveTimeLebesgue := inferInstanceAs
    (SFinite (((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal))
  let U := (positiveTimeLebesgue.prod P).map F
  have hBsec (B : Set ℝ) (t : ℝ≥0) :
      P {ω | (t : WithTop ℝ≥0) < reflectedSupExit X x a ω ∧ reflectAtSup X x t ω ∈ B} =
      P (Prod.mk t ⁻¹' (F ⁻¹' B)) := by
    apply measure_congr
    filter_upwards [hpaths] with ω hω
    change ((t : WithTop ℝ≥0) < reflectedSupExit X x a ω ∧ reflectAtSup X x t ω ∈ B) =
      (F (t,ω) ∈ B)
    rw [hω.1,hω.2 t]
    exact propext ⟨And.right,fun h => ⟨WithTop.coe_lt_top t,h⟩⟩
  have hpot : IsSupremumReflectedPotential P X 0 x a U := by
    refine ⟨le_rfl,hx,hxa.le,ha,?_⟩
    intro B hB
    change ((positiveTimeLebesgue.prod P).map F) B = _
    rw [Measure.map_apply hFm hB,Measure.prod_apply (hFm hB)]
    simp only [zero_mul, neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
    exact lintegral_congr (fun t => (hBsec B t).symm)
  have hsec (B : Set ℝ) (hB : MeasurableSet B) : Measurable (fun t : ℝ≥0 =>
      P {ω | (t : WithTop ℝ≥0) < reflectedSupExit X x a ω ∧ reflectAtSup X x t ω ∈ B}) := by
    have hh : Measurable (fun t => P (Prod.mk t ⁻¹' (F ⁻¹' B))) :=
      measurable_measure_prodMk_left (hFm hB)
    convert hh using 1
    funext t
    exact hBsec B t
  refine ⟨U,hpot,?_,hsec⟩
  have hn : ∃ n : ℕ, 0 < P {ω | x < X (n : ℝ≥0) ω} := by
    by_contra! hh
    have hC (n : ℕ) : ∀ᵐ ω ∂P, X (n : ℝ≥0) ω ≤ x := by
      apply ae_iff.mpr
      simpa only [not_le] using le_antisymm (hh n) bot_le
    have hτ : ∀ᵐ ω ∂P, tauPlus X x ω = ⊤ := by
      filter_upwards [ae_all_iff.mpr hC,hmon] with ω hw hm
      unfold tauPlus
      apply top_unique
      apply le_sInf
      rintro _ ⟨s,_,rfl,hs⟩
      obtain ⟨n,hn⟩ := exists_nat_gt s
      exact (hs.not_ge ((hm hn.le).trans (hw n))).elim
    have hz : (fun ω => discountedAt 0 (tauPlus X x ω)) =ᵐ[P] (fun _ => 0) :=
      hτ.mono (fun ω hw => by simp [hw,discountedAt])
    rw [integral_congr_ae hz,integral_zero] at hLap
    exact zero_ne_one hLap
  obtain ⟨n,hn⟩ := hn
  let s : ℝ≥0 := n
  let c := P {ω | x < X s ω}
  have hc : c ≠ 0 := hn.ne'
  have hCal : positiveTimeLebesgue (Ici s) = ⊤ := by
    rw [positiveTimeLebesgue, Measure.map_apply measurable_real_toNNReal measurableSet_Ici,
      Measure.restrict_apply' measurableSet_Ici]
    have he : Real.toNNReal ⁻¹' Ici s ∩ Ici (0 : ℝ) = Ici (s : ℝ) := by
      ext z
      constructor
      · rintro ⟨hz,hz0⟩
        have h : (s : ℝ) ≤ (z.toNNReal : ℝ) := hz
        simpa [Real.coe_toNNReal z hz0] using h
      · intro hz
        have hz0 : 0 ≤ z := (show 0 ≤ (s : ℝ) from s.2).trans hz
        refine ⟨?_,hz0⟩
        change (s : ℝ) ≤ (z.toNNReal : ℝ)
        rwa [Real.coe_toNNReal z hz0]
    rw [he, Real.volume_Ici]
  have hb (t : ℝ≥0) (hst : s ≤ t) : c ≤ P {ω | (t : WithTop ℝ≥0) <
      reflectedSupExit X x a ω ∧ reflectAtSup X x t ω ∈ ({0} : Set ℝ)} := by
    rw [hBsec {0}]
    apply measure_mono_ae
    filter_upwards [hmon,hEq] with ω hm he hω
    have hV : V (t,ω) = X t ω := (hR _ (fun r => (hYc ω r).1) t).trans (he t)
    have hn : x ≤ X t ω := (le_of_lt (show x < X s ω from hω)).trans (hm hst)
    change F (t,ω) ∈ ({0} : Set ℝ)
    simp [F,hV,max_eq_right (sub_nonpos.mpr hn)]
  rw [hpot.2.2.2.2 _ (measurableSet_singleton 0)]
  simp only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  apply top_unique
  calc
    ⊤ = ∫⁻ _ : ℝ≥0 in Ici s, c ∂positiveTimeLebesgue := by
      rw [lintegral_const,Measure.restrict_apply_univ,hCal,ENNReal.mul_top hc]
    _ ≤ ∫⁻ t : ℝ≥0 in Ici s, P {ω | (t : WithTop ℝ≥0) <
        reflectedSupExit X x a ω ∧ reflectAtSup X x t ω ∈ ({0} : Set ℝ)} ∂positiveTimeLebesgue := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := positiveTimeLebesgue) measurableSet_Ici] with t ht
      exact hb t ht
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
