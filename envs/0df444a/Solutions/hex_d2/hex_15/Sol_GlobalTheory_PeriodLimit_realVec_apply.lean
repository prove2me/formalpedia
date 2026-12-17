-- Prove2me | solution 1 for GlobalTheory.PeriodLimit.realVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:01.409368+00:00
-- url     : https://prove2.me/submissions/56817f7a-68fc-4b7e-9c2c-c7af360a47bc

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartUniformConstantsHalfPolydisc
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.PeriodLimit
namespace GlobalTheory.PeriodLimit
theorem _root_.solution {g : ℕ} (x : Fin g → ℝ) (i : Fin g) : realVec g x i = (x i : ℂ) := rfl
end GlobalTheory.PeriodLimit
