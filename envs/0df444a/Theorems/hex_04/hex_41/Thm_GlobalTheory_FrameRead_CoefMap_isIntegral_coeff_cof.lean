-- Prove2me | Theorems.hex_04.hex_41.Thm_GlobalTheory_FrameRead_CoefMap_isIntegral_coeff_cof
-- name    : GlobalTheory.FrameRead.CoefMap.isIntegral_coeff_cof
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:36:55.091997+00:00
-- url     : https://prove2.me/theorems/04419a98-0872-5a08-8f18-37c2275a3e49
-- title:
--   Coef Map: is Integral coeff cof
-- statement:
--   The Coef Map construction uses the is Integral coeff cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsIntegralCoeffCof.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsIntegralCoeffCof.lean#L71-L78

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_94.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameLetterGLActionRepresentationKeepsHarmonic
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InPsiOrConjugateUnit
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_73.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremalStatement
import Definitions.hex_1c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeadingMinorProductHarmonicGenerates
import Definitions.hex_0c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HodgeWeightDominanceConditionStatement
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemNabStdOfDetMulIntegral
import Definitions.hex_53.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsIntegralCoeffCof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FrameRead GlobalTheory.FrameRead.CoefMap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H) {n : ℕ}
  {Ix : Type} [Fintype Ix] (pl : Ix → (E →+* ℂ))

theorem GlobalTheory.FrameRead.CoefMap.isIntegral_coeff_cof {K : Type} [Field K] (P : MvPolynomial (LtN Dw n) K)
    (hP : ∀ m, P.coeff m ∈ (integralClosure ℤ K).toSubring) (m) : IsIntegral ℤ ((cof Dw pl K n P).coeff m) := by sorry
