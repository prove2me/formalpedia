-- Prove2me | Theorems.hex_34.hex_96.Thm_GlobalTheory_T_smooth_potential_truncation
-- name    : GlobalTheory.T.smooth_potential_truncation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:41:59.930915+00:00
-- url     : https://prove2.me/theorems/3496a569-fbec-5593-8e11-7a3e9b4dd5fe
-- title:
--   T: smooth potential truncation
-- statement:
--   The T construction uses the smooth potential truncation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPotentialTruncationStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothPotentialTruncationStatement.lean#L12-L13

import Mathlib
import Definitions.hex_c8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncation
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncationStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_potential_truncation : Hypotheses2 → HypothesesH → OnObj fun D O A T H h => ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ R : ℝ, 2 ≤ R → ∀ (u : Wt O.Y) (c : O.Y.Comp), (T.M c).Smooth (psiOf h x' R u c) := by sorry
