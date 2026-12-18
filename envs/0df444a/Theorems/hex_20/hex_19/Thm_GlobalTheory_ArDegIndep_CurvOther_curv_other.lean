-- Prove2me | Theorems.hex_20.hex_19.Thm_GlobalTheory_ArDegIndep_CurvOther_curv_other
-- name    : GlobalTheory.ArDegIndep.CurvOther.curv_other
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:19:24.104912+00:00
-- url     : https://prove2.me/theorems/20195f92-5c25-55d0-8dc8-68171950c631
-- title:
--   Curv Other: curv other
-- statement:
--   The Curv Other construction uses the curv other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialPshLimit.lean#L391-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialPshLimit.lean#L391-L440

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSnc
import Definitions.hex_a2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfMetWeightEqPotentialHolo
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialPshLimit
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option autoImplicit false
noncomputable section
open GlobalTheory.ArDegIndep.CurvOther GlobalTheory.ShFam GlobalTheory.Mean4O.CombForm GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts

theorem GlobalTheory.ArDegIndep.CurvOther.curv_other : Hypotheses2 → HypothesesH → OnObj fun D O A T H h =>
    ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ (c : O.Y.Comp) (u : Wt O.Y), (∀ τ, StrictAnti (u τ)) →
    ∀ σ : Fin ((T.M c).n + 1), ∃ (b : LocPot ((T.M c).X σ)) (p : (T.M c).X σ → ℝ),
      IsPoin ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) b p ∧ ∃ t : ℝ, ∀ᶠ R in atTop,
        PshOff ((T.M c).A σ) ((T.M c).Z σ)
          ((T.F c).th u σ + LocPot.ofFun (psiOf h x' R u c σ) + (b + LocPot.ofFun p).rsmul t) := by sorry
