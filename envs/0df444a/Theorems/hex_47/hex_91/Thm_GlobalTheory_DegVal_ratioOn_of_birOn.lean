-- Prove2me | Theorems.hex_47.hex_91.Thm_GlobalTheory_DegVal_ratioOn_of_birOn
-- name    : GlobalTheory.DegVal.ratioOn_of_birOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:52:29.453075+00:00
-- url     : https://prove2.me/theorems/479155b7-9c90-5c72-bc75-a8ab7e888c7c
-- title:
--   Deg Val: ratio On of bir On
-- statement:
--   The Deg Val construction uses the ratio On of bir On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsRatioOnComponentOfBirational.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsRatioOnComponentOfBirational.lean#L11-L13

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearSystemRatioOfDegreeOfGeneratesByRatiosStatement
import Definitions.hex_60.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsRatioOnComponentOfBirational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.DegVal

theorem GlobalTheory.DegVal.ratioOn_of_birOn : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r), ∀ (Z : Comp Xo c) (G : WTZ E), BirOn U Z G → RatioOn U Z G := by sorry
