-- Prove2me | Theorems.hex_3d.hex_2e.Thm_Kyprianou_Ch05_blackwellCutoffAntitoneRenewalLimitV1
-- name    : Kyprianou.Ch05.blackwellCutoffAntitoneRenewalLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:45:58.47866+00:00
-- url     : https://prove2.me/theorems/3d2e001f-7075-41c2-8d11-0da5f5a50516
-- title:
--   Key renewal limit for an integrable bounded antitone cutoff
-- statement:
--   A bounded antitone integrable cutoff has a reflected renewal convolution limit under the Blackwell interval limit.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.blackwellCutoffAntitoneRenewalLimitV1
    (V : Measure Real) (mu : Real) (hmu : 0 < mu)
    (hfinite : ∀ x : Real, V (Icc 0 x) ≠ ⊤)
    (hBlackwell : ∀ d : Real, 0 < d →
      Tendsto (fun x : Real => (V (Ioc x (x+d))).toReal)
        atTop (nhds (d/mu)))
    (g : Real → Real) (hg : Antitone g)
    (hn : ∀ t, 0 ≤ g t) (hb : ∀ t, g t ≤ 1)
    (y : Real) (hi : Integrable (fun t : Real => if y < t then g t else 0)) :
    Tendsto
      (fun x : Real => ∫ v in Icc 0 x, (if y < x-v then g (x-v) else 0) ∂V)
      atTop (nhds ((∫ t in Ici 0, (if y < t then g t else 0) ∂volume) / mu)) := by sorry
