-- Prove2me | solution 1 for Formalism.IndefR.Eqv.exists_lin_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:53.351875+00:00
-- url     : https://prove2.me/submissions/0e1bc442-8288-43bb-b9eb-0b4521caae43

import Definitions.hex_fb.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedContinuous
import Definitions.hex_0f.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterPLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} (Λ : (WO S T → ℂ) → ℂ)
    (hadd : ∀ f g, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g → Λ (f + g) = Λ f + Λ g)
    (hsmul : ∀ (c : ℂ) f, IsThetaFunO ψ S T f → Λ (c • f) = c * Λ f) :
    ∃ ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ, ∀ f, IsThetaFunO ψ S T f → ℓ f = Λ f := by
  let l0 : thetaSubO ψ S T →ₗ[ℂ] ℂ :=
    { toFun := fun f => Λ f.1
      map_add' := fun f g => hadd f.1 g.1 f.2 g.2
      map_smul' := fun c f => hsmul c f.1 f.2 }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend l0
  exact ⟨ℓ, fun f hf => LinearMap.congr_fun hℓ ⟨f, hf⟩⟩
end Formalism.IndefR.Eqv
