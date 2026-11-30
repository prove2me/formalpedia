-- Prove2me | solution 1 for GlobalTheory.T.norm_one_generated_of_split_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:43.808874+00:00
-- url     : https://prove2.me/submissions/61e6f9bd-115f-4ade-9e91-7ab130c7e189

import Mathlib
import Definitions.hex_c5.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotent
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotentStatement
import Theorems.hex_8e.hex_c9.Thm_GlobalTheory_CompanionTheory_SaGen_normOneGen_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [Field K] [Algebra F K] (e : K ⊗[F] E), e * e = e → e + sigR K σ e = 1 → e * sigR K σ e = 0 → NormOneGen (sigR K σ) := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.normOneGen_of_split | exact GlobalTheory.CompanionTheory.SaGen.normOneGen_of_split | (intros; apply GlobalTheory.CompanionTheory.SaGen.normOneGen_of_split <;> assumption)
end _root_.GlobalTheory.T
