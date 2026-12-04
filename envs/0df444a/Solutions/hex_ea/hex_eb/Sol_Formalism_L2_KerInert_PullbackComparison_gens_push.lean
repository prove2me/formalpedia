-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.gens_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:12:06.260702+00:00
-- url     : https://prove2.me/submissions/61cf8a2e-190d-4a56-863a-e81dd953512b

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_0c.hex_d7.Thm_Formalism_L2_KerInert_PullbackComparison_mem_smulLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h2 : star γ * γ = 1) (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (A : Matrix (Fin N') (Fin N) D.host.E)
    (hA : ∀ y ∈ M, A.mulVec y ∈ M') :
    ∀ x ∈ SDLat.smulLat γ M, (γ' * A * star γ).mulVec x ∈ SDLat.smulLat γ' M' := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_smulLat γ M x).1 hx
  have e : (star γ).mulVec (γ.mulVec y) = y := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
  exact (mem_smulLat γ' M' _).2 ⟨A.mulVec y, hA y hy, rfl⟩
end Formalism.L2.KerInert.PullbackComparison
