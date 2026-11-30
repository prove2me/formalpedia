-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.momSplit_of_momBN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:21.906932+00:00
-- url     : https://prove2.me/submissions/93cf8e47-3abd-4e99-b243-3c49de5b75fb

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Theorems.hex_4d.hex_20.Thm_Formalism_L2_Ker_I3_JetMomEq_momE_of_translateJetMomentLaw
import Theorems.hex_71.hex_55.Thm_Formalism_L2_Ker_I3_JetMomEq_firstMoment_of_idempotentLaw
import Theorems.hex_48.hex_76.Thm_Formalism_L2_Ker_I3_JetMomEq_secondMoment_of_idempotentLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q]) {N N' r : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
  (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (μ : Meas q r)
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution (h : MomBN B χ lam) : MomSplit D cc δ B χ q lam := by
  obtain ⟨Ω, hΩ, H⟩ := h
  refine ⟨Ω, hΩ, fun N N' L L' r b hA hB => ?_⟩
  obtain ⟨μ, hμ, h1, h2⟩ := H N N' L L' r b hA hB
  exact ⟨μ, hμ, momE_of_translateJetMomentLaw B χ lam Ω L L' b μ h1, firstMoment_of_idempotentLaw B χ lam Ω L L' b μ h1,
    secondMoment_of_idempotentLaw B χ lam Ω L L' b μ h2⟩
end Formalism.L2.Ker.I3.JetMomEq
