-- Prove2me | Theorems.hex_08.hex_16.Thm_GlobalTheory_LocalNormNegOne_exists_root_quadratic
-- name    : GlobalTheory.LocalNormNegOne.exists_root_quadratic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:45:40.182147+00:00
-- url     : https://prove2.me/theorems/0816e32c-ddf1-5de9-bb66-fe92a949bf4f
-- title:
--   Local Norm Neg One: exists root quadratic
-- statement:
--   The Local Norm Neg One construction uses the exists root quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRootQuadratic.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRootQuadratic.lean#L31-L39

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_99.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalNormNegOne
open Polynomial IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]

theorem GlobalTheory.LocalNormNegOne.exists_root_quadratic (p q x₀ : R) (h₀ : x₀ ^ 2 + p * x₀ + q ∈ maximalIdeal R)
    (h₁ : IsUnit (2 * x₀ + p)) : ∃ x : R, x ^ 2 + p * x + q = 0 ∧ x - x₀ ∈ maximalIdeal R := by sorry
