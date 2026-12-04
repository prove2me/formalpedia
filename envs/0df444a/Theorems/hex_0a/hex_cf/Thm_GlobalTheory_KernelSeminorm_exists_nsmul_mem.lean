-- Prove2me | Theorems.hex_0a.hex_cf.Thm_GlobalTheory_KernelSeminorm_exists_nsmul_mem
-- name    : GlobalTheory.KernelSeminorm.exists_nsmul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:34:00.64062+00:00
-- url     : https://prove2.me/theorems/0acfd87a-8e7f-5556-92b5-5e42d4b8e20d
-- title:
--   Kernel Seminorm: exists nsmul mem
-- statement:
--   The Kernel Seminorm construction uses the exists nsmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L15-L33

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_fa.hex_2a.Thm_GlobalTheory_SplitScalar_exists_nsmul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm

theorem GlobalTheory.KernelSeminorm.exists_nsmul_mem {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] {U : AddSubgroup G}
    (hU : IsOpen (U : Set G)) {K : Set G} (hK : IsCompact K) :
    ∃ m : ℕ, 0 < m ∧ ∀ x, (∀ k : ℕ, k • x ∈ K) → m • x ∈ U := by sorry
