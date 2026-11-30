-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.inverseClockPlateauLevelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:03:36.751071+00:00
-- url     : https://prove2.me/submissions/b2f86b84-6924-41c2-b5f6-70ac4c2f27d4

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Inside a strict inverse jump, a monotone clock equals the excursion label. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s t : NNReal) (hm : Monotone (fun u => L u w))
    (ha : excursionInverseClockLeftV2 L s w < (t : WithTop NNReal))
    (hb : (t : WithTop NNReal) < excursionInverseClockV2 L s w) :
    L t w = s := by
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge (sInf_le (show (t : WithTop NNReal) ∈
      (fun u : NNReal => (u : WithTop NNReal)) '' {u | s < L u w}
        from ⟨t, h, rfl⟩))) hb
  · by_contra! h
    have hs : s ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    have hinv : (t : WithTop NNReal) ≤ excursionInverseClockV2 L (L t w) w := by
      unfold excursionInverseClockV2
      apply le_sInf
      rintro _ ⟨v, hv, rfl⟩
      change (t : WithTop NNReal) ≤ (v : WithTop NNReal)
      exact WithTop.coe_le_coe.mpr (le_of_lt (lt_of_not_ge (fun hvt => (not_lt_of_ge (hm hvt)) hv)))
    have hleft : excursionInverseClockV2 L (L t w) w ≤
        excursionInverseClockLeftV2 L s w := by
      unfold excursionInverseClockLeftV2
      rw [if_neg hs]
      exact le_sSup ⟨L t w, h, rfl⟩
    exact (not_lt_of_ge (hinv.trans hleft)) ha
