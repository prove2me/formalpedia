-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.terminalExcursionTranslationAtSurvivingContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:43:30.922511+00:00
-- url     : https://prove2.me/submissions/e87bc733-3dfb-4b64-a06b-fab8a3c3a761

import Mathlib
import Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionDataTranslationAtContactV2
import Theorems.hex_01.hex_d5.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeTranslationAtAttainedLevelV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The terminal mark is unchanged by restarting at a surviving attained contact. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : L T w = s)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w)
    (hs : (s : WithTop NNReal) < totalLocalTimeV2 L w) :
    terminalExcursionV2 X L w =
      terminalExcursionV2 (fun r z => X (T+r) z-X T z)
        (fun r z => L (T+r) z-L T z) w := by
  classical
  let Y (r : NNReal) (z : Omega) := X (T+r) z-X T z
  let K (r : NNReal) (z : Omega) := L (T+r) z-L T z
  let U := totalLocalTimeV2 L w
  let V := totalLocalTimeV2 K w
  have hUV : U = (s : WithTop NNReal) + V :=
    Bridges.totalLocalTimeTranslationAtAttainedLevelV2 L w T s hm hT
  change terminalExcursionV2 X L w = terminalExcursionV2 Y K w
  change (s : WithTop NNReal) < U at hs
  change (if U = ⊤ then none else indexedExcursionV2 X L (U.untopD 0) w) =
    (if V = ⊤ then none else indexedExcursionV2 Y K (V.untopD 0) w)
  by_cases hv : V = ⊤
  · have hu : U = ⊤ := by rw [hUV,hv,WithTop.add_top]
    simp only [hu,hv,if_true]
  · obtain ⟨v, hv'⟩ := WithTop.ne_top_iff_exists.mp hv
    have hu : U = ((s+v : NNReal) : WithTop NNReal) := by rw [hUV,← hv',WithTop.coe_add]
    have hpos : 0 < v := by
      rw [hu,WithTop.coe_lt_coe] at hs
      exact (lt_add_iff_pos_right s).mp hs
    rw [hu,← hv']
    simp only [WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    unfold indexedExcursionV2
    rw [Bridges.canonicalExcursionDataTranslationAtContactV2 X L w T s v hm hT hpos hB hX]
