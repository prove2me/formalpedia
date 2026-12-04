-- Prove2me | Theorems.hex_2b.hex_b5.Thm_GlobalTheory_ArchNorm_sum_prod_le
-- name    : GlobalTheory.ArchNorm.sum_prod_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:05.927235+00:00
-- url     : https://prove2.me/theorems/2bb5b445-0807-57ea-abc0-5a824b736b7a
-- title:
--   Arch Norm: sum prod le
-- statement:
--   The Arch Norm construction uses the sum prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LatticeUnitNormSqNonneg.lean#L218-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LatticeUnitNormSqNonneg.lean#L218-L221

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanInfPosLogLe
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_18.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBoundStatement
import Definitions.hex_de.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedThetaStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ArchNorm

theorem GlobalTheory.ArchNorm.sum_prod_le {α β : Type} [Fintype α] [Fintype β] (g : α × β → ℝ) (X : ℝ) (h : ∀ p, g p ≤ X) :
    ∑ p, g p ≤ (Nat.card α : ℝ) * (Fintype.card β : ℝ) * X := by sorry
