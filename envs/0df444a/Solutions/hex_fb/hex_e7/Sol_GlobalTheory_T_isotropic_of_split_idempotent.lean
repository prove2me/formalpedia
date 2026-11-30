-- Prove2me | solution 1 for GlobalTheory.T.isotropic_of_split_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:59:49.955212+00:00
-- url     : https://prove2.me/submissions/6e210c5a-9e88-410a-a5a5-4b7a1bee8198

import Mathlib
import Definitions.hex_65.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotent
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_54.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotentStatement
import Theorems.hex_d5.hex_6b.Thm_GlobalTheory_CompanionTheory_SaGen_IsoSplit_isoAt_of_split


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
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), 2 ≤ M → IsHermND σ J → ∀ (K : Type) [Field K] [Algebra F K] (e : K ⊗[F] E), e * e = e → e + sigR K σ e = 1 → e * sigR K σ e = 0 → IsoAt K σ J := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.IsoSplit.isoAt_of_split | exact GlobalTheory.CompanionTheory.SaGen.IsoSplit.isoAt_of_split | (intros; apply GlobalTheory.CompanionTheory.SaGen.IsoSplit.isoAt_of_split <;> assumption)
end _root_.GlobalTheory.T
