-- Prove2me | Theorems.hex_48.hex_aa.Thm_GlobalTheory_Mean4O_An_QPolBd_qPol
-- name    : GlobalTheory.Mean4O.An.QPolBd.qPol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:48:54.660762+00:00
-- url     : https://prove2.me/theorems/48aa7507-73a3-5224-9c38-075678d23cdc
-- title:
--   QPol Bd: q Pol
-- statement:
--   The QPol Bd construction uses the q Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L192-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FirstChernLeviEqConstant.lean#L192-L195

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
attribute [instance] Man.top Man.cpt Man.t2 Man.ne
attribute [instance] Calc.grp Calc.mod
open GlobalTheory.Mean4O.An
variable {e : ℕ} {M : Man e} {ι : Type} [Fintype ι] {N : ℕ} (F : An M ι N) (j : ℕ)
omit [Fintype ι]

theorem GlobalTheory.Mean4O.An.QPolBd.qPol {F : An M ι N} {d : ι → Fin N → ℝ} (h : F.QPolBd d) : F.QPol d := by sorry
