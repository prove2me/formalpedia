-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.Kplug.k2b2_cps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:18:48.367816+00:00
-- url     : https://prove2.me/submissions/0d95c85d-7dcd-4665-afb3-da875339e7f3

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_82.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ContinuationPoleOrder
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set Metric GlobalTheory.Cont
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug
namespace PositivityTheory.Rg.Rsw.Kplug
theorem _root_.solution (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) :
    (cauchyPowerSeries f c R).coeff n =
      (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), (1 / (z - c)) ^ n • (z - c)⁻¹ • f z :=
  cauchyPowerSeries_apply f c R n 1
end PositivityTheory.Rg.Rsw.Kplug
