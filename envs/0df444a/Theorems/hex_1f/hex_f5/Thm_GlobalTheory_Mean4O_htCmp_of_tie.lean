-- Prove2me | Theorems.hex_1f.hex_f5.Thm_GlobalTheory_Mean4O_htCmp_of_tie
-- name    : GlobalTheory.Mean4O.htCmp_of_tie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:49:17.943198+00:00
-- url     : https://prove2.me/theorems/1ff5cb08-275a-5d08-a98e-24c16595b704
-- title:
--   Mean4 O: ht Cmp of tie
-- statement:
--   The Mean4 O construction uses the ht Cmp of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HtCmpOfTie.lean#L8-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HtCmpOfTie.lean#L8-L64

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_39.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HtCmpOfTie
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
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.htCmp_of_tie (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (A : SlopeTestRemainingChoices Y) (H : Ht Y) (P : T.Pts)
    (hF : ∀ c, (T.F c).FamS) (hT : HtTie A H P) (hL : LatCmp H P) : HtCmp A H := by sorry
