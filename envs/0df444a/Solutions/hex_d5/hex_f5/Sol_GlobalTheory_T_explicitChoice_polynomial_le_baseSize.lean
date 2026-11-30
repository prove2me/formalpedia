-- Prove2me | solution 1 for GlobalTheory.T.explicitChoice_polynomial_le_baseSize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:50:15.243236+00:00
-- url     : https://prove2.me/submissions/4b3a025a-2435-4624-84ff-9fdea8534da5

import Mathlib
import Definitions.hex_0d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoicePolynomialLeBaseSize
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoicePolynomialLeBaseSizeStatement
import Theorems.hex_0d.hex_2a.Thm_GlobalTheory_EX_szRow_poly_le_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SzRow (fun C D L => (((TOv L.sc : ℕ) : ℝ) * ((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) ^ 2 * Real.log L.sc.b * L.sc.x ^ C.T.Cb ≤ L.sc.b) ∧ (((TOv L.sc : ℕ) : ℝ) * ((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) ^ 2 * Real.log L.sc.b ≤ L.sc.b ^ (1 / 2 : ℝ)) ∧ (C.T.CbN * (D.R.r : ℝ) * D.R.m * D.R.k * (C.T.CP * zBase L ^ C.T.eP) ^ 2 * ((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) ^ 3 ≤ L.sc.b)) := by
  first | exact @GlobalTheory.EX.szRow_poly_le_b | exact GlobalTheory.EX.szRow_poly_le_b | (intros; apply GlobalTheory.EX.szRow_poly_le_b <;> assumption)
end _root_.GlobalTheory.T
