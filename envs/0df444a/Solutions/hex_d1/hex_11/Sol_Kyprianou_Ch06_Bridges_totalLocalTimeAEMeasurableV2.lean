-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.totalLocalTimeAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:46:26.642876+00:00
-- url     : https://prove2.me/submissions/115a5f34-58c8-4513-84ab-09bc322a17d1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The total clock remains measurable up to null sets for almost surely monotone paths. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ n : Nat, AEMeasurable (L n) P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    AEMeasurable (totalLocalTimeV2 L) P := by
  have hm' : AEMeasurable (fun w => ⨆ n : Nat, (L n w : WithTop NNReal)) P :=
    AEMeasurable.iSup (fun n => WithTop.measurable_coe.comp_aemeasurable (hL n))
  apply hm'.congr
  filter_upwards [hm] with w hw
  unfold totalLocalTimeV2
  apply le_antisymm
  · exact iSup_le fun n => le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) n
  · apply iSup_le
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (WithTop.coe_le_coe.mpr (hw hn)).trans
      (le_iSup (fun n : Nat => (L n w : WithTop NNReal)) n)
