-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionRemainingLifetimeAdditiveV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:30:27.515874+00:00
-- url     : https://prove2.me/submissions/fc55d749-b45e-4d09-aa4f-0c92781fc339

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal)
    (s : NNReal) (w : Omega)
    (hsurv : (s : WithTop NNReal) < totalLocalTimeV2 L w)
    (hfin : totalLocalTimeV2 L w ≠ ⊤) :
    ((totalLocalTimeV2 L w).untopD 0 - s + s = (totalLocalTimeV2 L w).untopD 0) := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hlife : (totalLocalTimeV2 L w).untopD 0 = v := by
    rw [← hv]
    exact WithTop.untopD_coe 0 v
  have h : (s : WithTop NNReal) < ((v : NNReal) : WithTop NNReal) := by
    rw [← hv] at hsurv
    exact hsurv
  have hlt : s < v :=
    WithTop.coe_lt_coe.mp h
  rw [hlife]
  exact tsub_add_cancel_of_le (le_of_lt hlt)
