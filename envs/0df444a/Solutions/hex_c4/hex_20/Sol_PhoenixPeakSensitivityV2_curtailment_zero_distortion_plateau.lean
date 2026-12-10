-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.curtailment_zero_distortion_plateau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:47:48.024577+00:00
-- url     : https://prove2.me/submissions/9e0208d1-636b-4a16-a676-5136bac20db2

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_50.hex_dc.Thm_PhoenixPeakSensitivityV2_windowSum_const

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (pBase deltaP : Int)
    (a D W R s : Nat) (hD : W + 2 * R ≤ D) (hs : s ≤ 2 * R)
    (hflat : ∀ i, a ≤ i → i < a + D → p i = pBase - deltaP) :
    windowSum p (a + s) W = (W : Int) * (pBase - deltaP) := by
  apply windowSum_const p (a + s) W (pBase - deltaP)
  intro i h1 h2
  exact hflat i (by omega) (by omega)
