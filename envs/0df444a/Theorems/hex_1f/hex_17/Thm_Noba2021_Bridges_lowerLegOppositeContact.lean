-- Prove2me | Theorems.hex_1f.hex_17.Thm_Noba2021_Bridges_lowerLegOppositeContact
-- name    : Noba2021.Bridges.lowerLegOppositeContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:56:26.656839+00:00
-- url     : https://prove2.me/theorems/1f1772a8-f4b2-5f36-9ca0-880c3ad97871
-- title:
--   Exact upper contact at the end of a lower-reflected leg
-- statement:
--   Invert the reserve around the band width and swap its Stieltjes regulators. The downcrossing clipping identity becomes the desired upper contact with no injection atom.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_9f.hex_0a.Thm_Noba2021_Bridges_upperLegOppositeContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.lowerLegOppositeContact (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (d : ℝ≥0) (hd : 0 < d) (ha : 0 < a) (L R : StieltjesFunction ℝ)
    (hband : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=0)
    (hdriver : Y (s+d)=Y s+p d)
    (hpath : ∀ t ∈ Ico s (s+d),
      R t=R s+LevyExtrema.SBA.runSup (fun u => -p u) (t-s).toNNReal ∧ L t=L s)
    (hup : a ≤ LevyExtrema.SBA.runSup (fun u => -p u) d-(-p d)) :
    Y (s+d)-L (s+d)+R (s+d)=a ∧ R (s+d)=leftLim R (s+d) := by sorry
