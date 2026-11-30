-- Prove2me | Theorems.hex_0b.hex_d9.Thm_GlobalTheory_CompanionTheory_PlaneSA_Additive_exists_approx_core
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_approx_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:21:47.353881+00:00
-- url     : https://prove2.me/theorems/0bd98155-c045-5385-bf93-b106c1de05cb
-- title:
--   Additive: exists approx core
-- statement:
--   The Additive construction uses the exists approx core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeakApproximationIntegral.lean#L182-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeakApproximationIntegral.lean#L182-L269

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_approx_core (s : Pl F) (T₁ : Finset (InfinitePlace F))
    (T₂ : Finset (HeightOneSpectrum (𝓞 F))) (h₁ : ∀ w ∈ T₁, (Sum.inl w : Pl F) ≠ s)
    (h₂ : ∀ v ∈ T₂, (Sum.inr v : Pl F) ≠ s)
    (cI : ∀ w : InfinitePlace F, w.Completion) (OI : ∀ w : InfinitePlace F, Set w.Completion)
    (hOI : ∀ w ∈ T₁, OI w ∈ 𝓝 (cI w))
    (cF : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (OF : ∀ v : HeightOneSpectrum (𝓞 F), Set (v.adicCompletion F))
    (hOF : ∀ v ∈ T₂, IsOpen (OF v) ∧ cF v ∈ OF v) :
    ∃ t : F, (∀ w ∈ T₁, algebraMap F w.Completion t ∈ OI w) ∧
      (∀ v ∈ T₂, algebraMap F (v.adicCompletion F) t ∈ OF v) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T₂ → (Sum.inr v : Pl F) ≠ s →
        algebraMap F (v.adicCompletion F) t ∈ v.adicCompletionIntegers F := by sorry
