-- Prove2me | Theorems.hex_21.hex_a4.Thm_GlobalTheory_Harm_isWeightedHomogeneous_rename_iff
-- name    : GlobalTheory.Harm.isWeightedHomogeneous_rename_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:42:58.415135+00:00
-- url     : https://prove2.me/theorems/21a4c5f8-006b-4d75-866e-d7ca9a93af90
-- title:
--   Harm: is Weighted Homogeneous rename iff
-- statement:
--   The Harm construction uses the is Weighted Homogeneous rename iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoordLetterEquivApplyConjugate.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoordLetterEquivApplyConjugate.lean#L14-L28

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjEmbRt
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.Harm

theorem GlobalTheory.Harm.isWeightedHomogeneous_rename_iff {R σ τ M : Type*} [CommSemiring R] [AddCommMonoid M]
    {f : σ → τ} (hf : Function.Injective f) (w : τ → M) (P : MvPolynomial σ R) (d : M) :
    IsWeightedHomogeneous w (rename f P) d ↔ IsWeightedHomogeneous (w ∘ f) P d := by sorry
