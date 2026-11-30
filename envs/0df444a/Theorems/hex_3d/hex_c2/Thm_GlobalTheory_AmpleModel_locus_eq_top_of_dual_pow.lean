-- Prove2me | Theorems.hex_3d.hex_c2.Thm_GlobalTheory_AmpleModel_locus_eq_top_of_dual_pow
-- name    : GlobalTheory.AmpleModel.locus_eq_top_of_dual_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:56:10.160324+00:00
-- url     : https://prove2.me/theorems/3dc2f53f-73df-4a30-8eba-4b2f0e1b54f3
-- title:
--   Ample Model: locus eq top of dual pow
-- statement:
--   The Ample Model construction uses the locus eq top of dual pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/LocusEqTopOfDualPow.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/LocusEqTopOfDualPow.lean#L18-L53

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

theorem GlobalTheory.AmpleModel.locus_eq_top_of_dual_pow [IrreducibleSpace X] (hF : IsField Γ(X, ⊤)) {L : LB X} (hL : L.IsLB) {n : ℕ}
    (hn : 1 ≤ n) (t : (lbPow (CechPic.dual L) n).Sec) (ht : nonzeroLocus t ≠ ⊥) (s : L.Sec)
    (hs : nonzeroLocus s ≠ ⊥) : nonzeroLocus s = ⊤ := by sorry
