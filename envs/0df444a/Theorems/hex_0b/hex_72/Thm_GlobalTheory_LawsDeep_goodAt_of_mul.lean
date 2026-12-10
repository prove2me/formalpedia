-- Prove2me | Theorems.hex_0b.hex_72.Thm_GlobalTheory_LawsDeep_goodAt_of_mul
-- name    : GlobalTheory.LawsDeep.goodAt_of_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:43:14.875121+00:00
-- url     : https://prove2.me/theorems/0b728cae-14e1-55ca-8549-4a29b96ad407
-- title:
--   Laws Deep: good At of mul
-- statement:
--   The Laws Deep construction uses the good At of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformizationLawsOfGoodDeepCover.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexUniformizationLawsOfGoodDeepCover.lean#L12-L19

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_02.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsOfPrincipalLevelFieldOfDefinitionStatement
import Definitions.hex_90.hex_6e.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_W0EqOfRtEq
import Definitions.hex_b7.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtMain
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.CovTop
open GlobalTheory GlobalTheory.LawsDeep

theorem GlobalTheory.LawsDeep.goodAt_of_mul {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (l l₂ : Level H) (b : ℕ) (hM : l₂.M = l.M * b) (hl : ∀ p : ℕ, p.Prime → l.GoodAt p) (p : ℕ) (hp : p.Prime) :
    l₂.GoodAt p := by sorry
