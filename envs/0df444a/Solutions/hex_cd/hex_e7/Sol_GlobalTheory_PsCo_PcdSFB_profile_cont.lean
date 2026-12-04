-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdSFB.profile_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:33:52.239085+00:00
-- url     : https://prove2.me/submissions/fc3eb36e-517e-4fbb-84c7-8edd1c1a3027

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped ContDiff
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB
namespace GlobalTheory.PsCo.PcdSFB
theorem _root_.solution {N : ℕ} {G : ℝ → ℝ} (hG : IsProfile N G) (k : ℕ) : Continuous (iteratedDeriv k G) :=
  hG.1.continuous_iteratedDeriv k (by exact_mod_cast le_top)
end GlobalTheory.PsCo.PcdSFB
