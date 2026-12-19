-- Prove2me | solution 1 for GlobalTheory.T.arithmetic_riemann_roch_abelian_quoted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T14:45:29.747084+00:00
-- url     : https://prove2.me/submissions/7753a621-3d60-46d4-bc25-2a0fdc766dd3

import Mathlib
import Definitions.hex_c1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticRiemannRochAbelianQuoted
import Mathlib
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_69.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticRiemannRochAbelianPrintedStatement
import Theorems.hex_6b.hex_36.Thm_GlobalTheory_arithRiemannRochAbelian_of_knownResults_known


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ArithRiemannRoch → GlobalTheory.Published.ArithRiemannRochAbelian := by
  first | exact @GlobalTheory.arithRiemannRochAbelian_of_knownResults_known | exact GlobalTheory.arithRiemannRochAbelian_of_knownResults_known | (intros; apply GlobalTheory.arithRiemannRochAbelian_of_knownResults_known <;> assumption)
end _root_.GlobalTheory.T
