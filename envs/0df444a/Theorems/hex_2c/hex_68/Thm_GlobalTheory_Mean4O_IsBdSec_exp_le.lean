-- Prove2me | Theorems.hex_2c.hex_68.Thm_GlobalTheory_Mean4O_IsBdSec_exp_le
-- name    : GlobalTheory.Mean4O.IsBdSec.exp_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:49:24.772354+00:00
-- url     : https://prove2.me/theorems/2c681842-58eb-5a37-a610-c724d03a8058
-- title:
--   Is Bd Sec: exp le
-- statement:
--   The Is Bd Sec construction uses the exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L52-L54

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X)

theorem GlobalTheory.Mean4O.IsBdSec.exp_le {L : LocPot X} {s : X → X → ℂ} (h : IsBdSec A Z r L s) (x : X) (hx : x ∉ Z) : Real.exp 1 ≤ r x := by sorry
