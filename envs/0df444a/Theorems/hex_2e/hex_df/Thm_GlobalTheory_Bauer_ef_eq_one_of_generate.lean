-- Prove2me | Theorems.hex_2e.hex_df.Thm_GlobalTheory_Bauer_ef_eq_one_of_generate
-- name    : GlobalTheory.Bauer.ef_eq_one_of_generate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:28:48.749698+00:00
-- url     : https://prove2.me/theorems/2edf79d1-536a-5ede-aa7e-6e8cbaf3f370
-- title:
--   Bauer: ef eq one of generate
-- statement:
--   The Bauer construction uses the ef eq one of generate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L187-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L187-L220

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer

theorem GlobalTheory.Bauer.ef_eq_one_of_generate (K R M T : Type) [Field K] [NumberField K] [Field R] [NumberField R]
    [Field M] [NumberField M] [Field T] [NumberField T] [Algebra K R] [Algebra K M] [Algebra K T]
    [Algebra R T] [Algebra M T] [IsScalarTower K R T] [IsScalarTower K M T]
    (hgen : ∀ (N : Type) [Field N] [Algebra K N] (φ ψ : T →ₐ[K] N),
      (∀ x : R, φ (algebraMap R T x) = ψ (algebraMap R T x)) →
      (∀ x : M, φ (algebraMap M T x) = ψ (algebraMap M T x)) → φ = ψ)
    (Q : Ideal (𝓞 T)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hR : (Q.under (𝓞 R)).ramificationIdx (𝓞 K) * (Q.under (𝓞 R)).inertiaDeg (𝓞 K) = 1)
    (hM : (Q.under (𝓞 M)).ramificationIdx (𝓞 K) * (Q.under (𝓞 M)).inertiaDeg (𝓞 K) = 1) :
    Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) = 1 := by sorry
