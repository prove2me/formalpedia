-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents.level_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:41.102127+00:00
-- url     : https://prove2.me/submissions/f702f999-3c2a-4c92-8b21-8f8d711b9754

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField Matrix
open scoped ComplexOrder
variable {R : Ranks}
variable {H : Host R} {n : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
theorem _root_.solution (H : Host R) : 0 < level H := Nat.mul_pos (H.g_prime 0).pos (H.g_prime 1).pos
end GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
