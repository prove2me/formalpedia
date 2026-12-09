-- Prove2me | Theorems.hex_2e.hex_14.Thm_Noba2021_Bridges_canonicalCashAfterSilentAnchor
-- name    : Noba2021.Bridges.canonicalCashAfterSilentAnchor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:08:39.565505+00:00
-- url     : https://prove2.me/theorems/2e14bd13-0ffa-5949-90ef-de0c4ea6e31f
-- title:
--   Exact discounted canonical cash after a silent first-exit anchor
-- statement:
--   No control acts earlier than the anchor. Translate the true Stieltjes measures and restart the canonical regulator, including its initial exit overshoot atom.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Theorems.hex_8c.hex_74.Thm_Noba2021_Bridges_barrierRestartBeforeCash
import Theorems.hex_f0.hex_ca.Thm_Noba2021_Bridges_discountedStieltjesTranslation
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.canonicalCashAfterSilentAnchor (Y Z : ℝ → ℝ) (s a q : ℝ) (hy : PathHyp Y a)
    (hz : PathHyp Z a) (hm : Measurable Y)
    (hZ : ∀ t, Z t=if t<0 then 0 else Y (s+t))
    (L R : StieltjesFunction ℝ) (hL0 : ∀ t<0,L t=0) (hR0 : ∀ t<0,R t=0)
    (hb : ∀ t, Y t-L t+R t∈Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t<a}=0)
    (hR : R.measure {t | 0<Y t-L t+R t}=0)
    (hBefore : ∀ t<s, Y t∈Icc 0 a) :
    discountedIntegral q (fun t : ℝ≥0 => L t) =
       ENNReal.ofReal (Real.exp (-q*s))*discountedIntegral q (fun t : ℝ≥0 => Lst Z a t) ∧
    discountedIntegral q (fun t : ℝ≥0 => R t) =
       ENNReal.ofReal (Real.exp (-q*s))*discountedIntegral q (fun t : ℝ≥0 => Rst Z a t) := by sorry
