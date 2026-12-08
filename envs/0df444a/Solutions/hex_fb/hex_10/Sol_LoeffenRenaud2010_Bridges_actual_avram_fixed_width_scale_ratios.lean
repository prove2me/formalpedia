-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_fixed_width_scale_ratios
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:20:01.490144+00:00
-- url     : https://prove2.me/submissions/ef7a169a-cfeb-4298-b6b9-4bdbda060e1e

import Theorems.hex_c6.hex_42.Thm_LoeffenRenaud2010_Bridges_strict_exit_fixed_width_exhaustion
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_c4.hex_8c.Thm_Kyprianou_Ch08_StageB_sourceSuppliedUpperIntervalScaleRatioV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Mathlib.Tactic.Linarith
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_da.hex_5f.Thm_LoeffenRenaud2010_Bridges_avram_scale_as_chapter_eight
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    : (∀ x : ℝ, 0 < x → 0 < W x) ∧
      (∀ a : ℝ, 0 < a →
        MonotoneOn (fun x : ℝ => W x / W (x+a)) (Ioi 0) ∧
        (∀ x : ℝ, 0 < x → W x / W (x+a) ≤ Real.exp (-φ*a)) ∧
        Tendsto (fun x : ℝ => W x / W (x+a)) atTop (𝓝 (Real.exp (-φ*a)))) := by
  classical
  obtain ⟨Z,mZ,κ,hκ,G,Y,hpath,hc,hσ,hν⟩ :=
    LoeffenRenaud2010.Bridges.canonical_real_path_law X
  letI : MeasurableSpace Z := mZ
  let Q : Measure Z := P.map κ
  letI : IsProbabilityMeasure Q := Y.isProbability
  have hψ (r : ℝ) : X.ψ r = Y.ψ r := by
    unfold SpectrallyNegativeLevy.ψ
    rw [hc,hσ,hν]
  have hNA := LoeffenRenaud2010.Bridges.positive_exponent_not_antitone Y φ hφ.le
    (by rw [← hψ,hr.1.2]; exact hq)
  have hYm (t : ℝ≥0) : Measurable (Y.X t) := (Y.adapted t).mono (G.le t) le_rfl
  have hJ : Measurable (fun z : ℝ≥0 × Z => Y.X z.1 z.2) := by
    exact AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y.X
      hYm (fun w t => Y.rightCont w t)
  have hL := Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process Q G Y
  obtain ⟨D,hDY,hD⟩ :=
    Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram
      Q G Y hL hJ hNA X.ψ (fun r _ => hψ r)
  obtain ⟨S,hS,_⟩ := Kyprianou.Ch08.StageB.source_result81_scale_exists_positive Z Q D X.ψ hD
  obtain ⟨hW',hPhi⟩ := LoeffenRenaud2010.Bridges.avram_scale_as_chapter_eight X q φ hq hφ hr hconv hψ0 W hW
  let F (d : ℝ) := if d = q then W else S d
  have hF : Kyprianou.Ch08.StageB.HasSourceScaleFamily X.ψ F := by
    intro d hd
    by_cases h : d = q
    · simpa [F,h] using hW'
    · simpa [F,h] using hS d hd
  have hl (w : Z) (t : ℝ≥0) : ∀ᶠ x in (atTop : Filter ℝ),
      (t : WithTop ℝ≥0) ≤ Kyprianou.Ch08.tauMinus (Kyprianou.Ch08.StageB.shifted D.X x) 0 w := by
    obtain ⟨B,hB⟩ := AvramDividend.Classical.levy_path_bddBelow_finite_horizon Y t w
    filter_upwards [eventually_ge_atTop (-B)] with x hx
    rw [hDY]
    unfold Kyprianou.Ch08.tauMinus
    apply le_sInf
    rintro _ ⟨z,_,rfl,hz⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! h
    have H := hB (show Y.X z w ∈ {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = Y.X s w}
      from ⟨z,h.le,rfl⟩)
    change x + Y.X z w < 0 at hz
    linarith
  have H (x b : ℝ) (hb : 0 < b) (hxb : x ≤ b) :=
    Kyprianou.Ch08.StageB.sourceSuppliedUpperIntervalScaleRatioV1 Z Q D X.ψ F hD hF q x b hq.le hb hxb
  have hpos (x : ℝ) (hx : 0 < x) : 0 < W x := by simpa [F] using (H x x hx le_rfl).1
  refine ⟨hpos, ?_⟩
  intro a ha
  have he (x : ℝ) (hx : 0 < x) : Kyprianou.Ch08.StageB.upBeforeDownExpectation Q D.X q x (x+a) =
      W x / W (x+a) := by
    simpa [F] using (H x (x+a) (by linarith) (by linarith)).2
  obtain ⟨hM,hT⟩ := LoeffenRenaud2010.Bridges.strict_exit_fixed_width_exhaustion Q D.X
    (by rw [hDY]; exact hYm) (by rw [hDY]; exact fun w t => Y.rightCont w t) hl q a hq.le
  rw [(Kyprianou.Ch08.StageB.sourceUpperPassageTransformV1 Z Q D X.ψ hD).2 q hq.le a ha.le,hPhi] at hT
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    change W x / W (x+a) ≤ W y / W (y+a)
    rw [← he x hx,← he y hy]
    exact hM hxy
  · intro x hx
    change W x / W (x+a) ≤ Real.exp (-φ*a)
    rw [← he x hx]
    exact hM.ge_of_tendsto hT x
  · exact hT.congr' ((eventually_gt_atTop (0 : ℝ)).mono he)
