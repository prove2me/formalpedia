-- Prove2me | Theorems.hex_3e.hex_3a.Thm_GlobalTheory_FrameRead_inPsi_or_conjugate_unit
-- name    : GlobalTheory.FrameRead.inPsi_or_conjugate_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:36:42.956111+00:00
-- url     : https://prove2.me/theorems/3e3aaca2-3228-5f37-a44c-257ca0ee6406
-- title:
--   Frame Read: in Psi or conjugate unit
-- statement:
--   The Frame Read construction uses the in Psi or conjugate unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrConjugateUnit.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrConjugateUnit.lean#L11-L20

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InPsiOrInPsiConjugate
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InPsiOrConjugateUnit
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrameRead

theorem GlobalTheory.FrameRead.inPsi_or_conjugate_unit {E : Type} [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (τ : E →+* ℂ) :
    InPsi H τ ∨ InPsi H (ComplexEmbedding.conjugate τ) := by sorry
