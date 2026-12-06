-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianTiltFromChapterEightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:29:03.844192+00:00
-- url     : https://prove2.me/submissions/855454d6-7afa-4ac9-8fab-b20ad62d5de3

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_3e.hex_de.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2_actual_height_law
import Theorems.hex_a2.hex_c5.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2_scale_representation
import Theorems.hex_e4.hex_7f.Thm_Kyprianou_Ch08_StageB_tiltedScale_monotone_of_excursionRepresentationV1
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The exact Chapter 9 scale at positive q has nondecreasing damping
at the Chapter 8 right root. The root exceeds one if ψ(1)<q. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : Kyprianou.Ch09.B1.IsScale ψ q W)
    (hV : HasSourceScaleFamily ψ V)
    (hDom : IsScaleTransformDomainBridge ψ q)
    (hq : ψ 1 < q) :
    let φ := Phi ψ q
    1 < φ ∧ MonotoneOn W (Ici 0) ∧
      MonotoneOn (fun y => Real.exp (-φ * y) * W y) (Ici 0) := by
  intro φ
  have hq0 : 0 ≤ q := hDom.1.1
  have hVq := hV q hq0
  have hSame := Kyprianou.Ch09.sourceScaleEqChapterEightV1 ψ q W (V q) hW hVq hDom
  have hφ : 1 < φ := by
    by_contra! hb
    rcases eq_or_lt_of_le hb with he | he
    · have hr : ψ φ = q := hDom.1.2.1.2
      rw [he] at hr
      exact hq.ne hr
    · exact (((hDom.2 1 zero_le_one).1 he).not_ge hq.le)
  have hMon : MonotoneOn W (Ici 0) := hSame.symm ▸ hVq.2.2.2.2.1
  obtain ⟨n, hn⟩ := source_result8_2_v2_actual_height_law P D ψ V hψ hV q hq0
  have hRep := source_result8_2_v2_scale_representation P D ψ V hψ hV q hq0 n hn
  have hTilt := tiltedScale_monotone_of_excursionRepresentationV1 ψ (V q) q n hVq hRep
  rw [← hSame] at hTilt
  exact ⟨hφ, hMon, hTilt⟩
