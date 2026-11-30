-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:49:46.924133+00:00
-- url     : https://prove2.me/submissions/5fdb964d-5745-4f0e-a015-3a512fb19fd1

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution [NumberField E] {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  apply τ.injective
  rw [h.2.2.2, h.2.2.2, star_star]
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
