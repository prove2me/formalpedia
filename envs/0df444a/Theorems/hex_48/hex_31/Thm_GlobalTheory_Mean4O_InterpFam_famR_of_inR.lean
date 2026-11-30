-- Prove2me | Theorems.hex_48.hex_31.Thm_GlobalTheory_Mean4O_InterpFam_famR_of_inR
-- name    : GlobalTheory.Mean4O.InterpFam.famR_of_inR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:42:17.101925+00:00
-- url     : https://prove2.me/theorems/48316467-b3b5-5750-8f84-446fe0f260b1
-- title:
--   Interp Fam: fam R of in R
-- statement:
--   The Interp Fam construction uses the fam R of in R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L254-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L254-L288

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam

theorem GlobalTheory.Mean4O.InterpFam.famR_of_inR (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (c : Y.Comp)
    (ha : ∀ σ, IsPsh ((T.M c).A σ) ((T.F c).a σ)) (hS : (T.F c).Size) (hR : (T.F c).InR Y.j) :
    (T.F c).FamR Y.j := by sorry
