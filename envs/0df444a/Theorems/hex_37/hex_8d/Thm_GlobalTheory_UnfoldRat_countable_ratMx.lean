-- Prove2me | Theorems.hex_37.hex_8d.Thm_GlobalTheory_UnfoldRat_countable_ratMx
-- name    : GlobalTheory.UnfoldRat.countable_ratMx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:35.406379+00:00
-- url     : https://prove2.me/theorems/378d1534-5bb7-5596-ad76-b1b7a3997cb1
-- title:
--   Unfold Rat: countable rat Mx
-- statement:
--   The Unfold Rat construction uses the countable rat Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralParametricUnfoldRationalTranslates.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralParametricUnfoldRationalTranslates.lean#L18-L21

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_57.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralParametricUnfoldRationalTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnfoldRat

theorem GlobalTheory.UnfoldRat.countable_ratMx (D : D7) (m n : ℕ) : Countable (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.ratMx D m n) := by sorry
