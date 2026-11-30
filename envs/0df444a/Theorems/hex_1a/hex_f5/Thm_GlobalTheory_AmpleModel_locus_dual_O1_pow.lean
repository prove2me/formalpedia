-- Prove2me | Theorems.hex_1a.hex_f5.Thm_GlobalTheory_AmpleModel_locus_dual_O1_pow
-- name    : GlobalTheory.AmpleModel.locus_dual_O1_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:21:27.851321+00:00
-- url     : https://prove2.me/theorems/1af55e12-e1f8-441d-99a2-c13e433317e2
-- title:
--   Ample Model: locus dual O1 pow
-- statement:
--   The Ample Model construction uses the locus dual O1 pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/LocusEqTopOfDualPow.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/LocusEqTopOfDualPow.lean#L98-L100

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmpleModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LBGerm GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
variable (K : Type) [Field K] (N : ℕ)

theorem GlobalTheory.AmpleModel.locus_dual_O1_pow {n : ℕ} (hn : 1 ≤ n) (t : (lbPow (CechPic.dual (O1 K 1)) n).Sec) : nonzeroLocus t = ⊥ := by sorry
