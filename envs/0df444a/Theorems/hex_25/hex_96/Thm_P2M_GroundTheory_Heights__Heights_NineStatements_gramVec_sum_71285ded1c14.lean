-- Prove2me | Theorems.hex_25.hex_96.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_gramVec_sum_71285ded1c14
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_gramVec_sum_71285ded1c14
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:45:06.419906+00:00
-- url     : https://prove2.me/theorems/2596f755-0059-52a6-9032-ac9d1b8d0eb6
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements gram Vec sum 71285ded1c14: P2 M Ground Theory Heights  Heights Nine Statements gram Vec sum 71285ded1c14
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements gram Vec sum 71285ded1c14 construction uses the P2 M Ground Theory Heights  Heights Nine Statements gram Vec sum 71285ded1c14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L30-L33

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {k : ℕ}
variable {ρ m : Type} [Fintype ρ] [Fintype m]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_gramVec_sum_71285ded1c14 (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) :
    gramVec (Sum.elim v u) = Matrix.fromBlocks (gramVec v) ((colMat v)ᴴ * colMat u)
      ((colMat u)ᴴ * colMat v) (gramVec u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«gramVec_sum» := P2M_GroundTheory_Heights__Heights_NineStatements_gramVec_sum_71285ded1c14
