-- Prove2me | solution 1 for GlobalTheory.T.top_degree_difference_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:31:06.407307+00:00
-- url     : https://prove2.me/submissions/768b7c84-f44f-4c02-9a62-d613805d6741

import Mathlib
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDifferenceTelescoping
import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_61.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDifferenceTelescopingStatement
import Theorems.hex_2f.hex_98.Thm_GlobalTheory_Mean4O_Calc_top_add_ar_sub
import Theorems.hex_a4.hex_e7.Thm_GlobalTheory_Mean4O_top_add_ar_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (M : Man e) (K : Calc M) (v : K.V) (φ φ' : M.Fun), M.Smooth φ → M.Smooth φ' → K.top (v + K.ar φ) - K.top (v + K.ar φ') = ∑ i ∈ Finset.range (e + 1), M.int (fun k : Fin e => K.c1 (if (k : ℕ) < i then v + K.ar φ else v + K.ar φ')) (φ - φ') := by
  first | exact @GlobalTheory.Mean4O.Calc.top_add_ar_sub | exact GlobalTheory.Mean4O.Calc.top_add_ar_sub | (intros; apply GlobalTheory.Mean4O.Calc.top_add_ar_sub <;> assumption)
end _root_.GlobalTheory.T
