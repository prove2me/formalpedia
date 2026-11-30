-- Prove2me | Theorems.hex_2f.hex_8b.Thm_GlobalTheory_AmpleModel_ample_not_quasiAffine
-- name    : GlobalTheory.AmpleModel.ample_not_quasiAffine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:43:09.679183+00:00
-- url     : https://prove2.me/theorems/2f8bdac4-1d0a-5c80-b2c6-3652be9259e4
-- title:
--   Ample Model: ample not quasi Affine
-- statement:
--   The Ample Model construction uses the ample not quasi Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/LocusEqTopOfDualPow.lean#L126-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/LocusEqTopOfDualPow.lean#L126-L127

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

theorem GlobalTheory.AmpleModel.ample_not_quasiAffine : IsAmpleLB (O1 K 1) ∧ ¬ (PSpace K 1).IsQuasiAffine := by sorry
