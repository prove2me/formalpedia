-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.terminalExcursionPlateauV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:48:10.521314+00:00
-- url     : https://prove2.me/submissions/60ba1b87-ffef-4c02-9090-0a93a4b25398

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A finite attained clock ceiling has a terminal inverse jump. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T : NNReal)
    (hmax : ∀ t : NNReal, L t w ≤ L T w) :
    totalLocalTimeV2 L w = (L T w : WithTop NNReal) ∧
    excursionInverseClockV2 L (L T w) w = ⊤ ∧
    excursionInverseClockLeftV2 L (L T w) w ≤ (T : WithTop NNReal) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold totalLocalTimeV2
    exact le_antisymm (iSup_le fun t => by exact_mod_cast hmax t)
      (le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) T)
  · unfold excursionInverseClockV2
    have he : {t : NNReal | L T w < L t w} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht => (not_lt_of_ge (hmax t)) ht
    rw [he, image_empty, sInf_empty]
  · unfold excursionInverseClockLeftV2
    split
    · exact zero_le
    · apply sSup_le
      rintro _ ⟨u, hu, rfl⟩
      unfold excursionInverseClockV2
      apply sInf_le
      exact ⟨T, hu, rfl⟩
