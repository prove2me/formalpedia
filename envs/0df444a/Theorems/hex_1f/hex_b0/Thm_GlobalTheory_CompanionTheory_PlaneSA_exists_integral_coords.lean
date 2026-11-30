-- Prove2me | Theorems.hex_1f.hex_b0.Thm_GlobalTheory_CompanionTheory_PlaneSA_exists_integral_coords
-- name    : GlobalTheory.CompanionTheory.PlaneSA.exists_integral_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:14.127147+00:00
-- url     : https://prove2.me/theorems/1fb06c08-1fb1-5186-8a61-edb1da4d87d3
-- title:
--   Plane SA: exists integral coords
-- statement:
--   The Plane SA construction uses the exists integral coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIntegralTraceAlmostAll.lean#L38-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIntegralTraceAlmostAll.lean#L38-L60

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_46.hex_18.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitNormFormAtOddPlace
import Definitions.hex_b0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIntegralTraceAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA

theorem GlobalTheory.CompanionTheory.PlaneSA.exists_integral_coords {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {D B t : v.adicCompletion F} (h2 : Valued.v (2 : v.adicCompletion F) = 1) (hD : Valued.v D = 1)
    (hB : Valued.v B = 1) (ht : t ∈ v.adicCompletionIntegers F) :
    ∃ a₀ ∈ v.adicCompletionIntegers F, ∃ a₁ ∈ v.adicCompletionIntegers F,
      ∃ a₂ ∈ v.adicCompletionIntegers F, ∃ a₃ ∈ v.adicCompletionIntegers F,
        2 * a₀ = t ∧ a₀ ^ 2 - D * a₁ ^ 2 - B * a₂ ^ 2 + D * B * a₃ ^ 2 = 1 := by sorry
