-- Prove2me | solution 1 for GlobalTheory.T.normalisedBlowup_ampleDivisor_compactification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T05:58:49.709596+00:00
-- url     : https://prove2.me/submissions/1ec817c8-0caa-4484-a11a-3ba063b29a8f

import Mathlib
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedBlowupAmpleDivisorCompactification
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_5f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedBlowupAmpleDivisorCompactificationStatement
import Theorems.hex_02.hex_fe.Thm_GlobalTheory_PoincTop_poinSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PoinSt := by
  first | exact @GlobalTheory.PoincTop.poinSt | exact GlobalTheory.PoincTop.poinSt | (intros; apply GlobalTheory.PoincTop.poinSt <;> assumption)
end _root_.GlobalTheory.T
