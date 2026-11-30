-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.x_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:04:02.330009+00:00
-- url     : https://prove2.me/submissions/a7e294e5-20fe-4fe0-8ff0-b65592ef2311

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution (z : ℂ) : M.x z =
    ℘[M.L] z / M.c ^ 2 - (M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) / 12 := by
  simp only [Mdl.x, WeierstrassCurve.b₂, map_div₀, map_add, map_mul, map_pow, map_ofNat]
end GlobalTheory.MomOne.UW
