-- Prove2me | solution 1 for PI.OmLocU.Orb.sigma_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:05:42.27553+00:00
-- url     : https://prove2.me/submissions/8991a115-e94f-40bf-85cf-1eae72c64378

import Mathlib
import Definitions.hex_46.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfUnitV
import Definitions.hex_2b.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.Orb
theorem _root_.solution (hcm : IsCMExt F E σ) (x : E) : σ (σ x) = x := by
  let τ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply τ.toRingHom.injective
  have h1 := hcm.2.2.2 τ.toRingHom (σ x)
  have h2 := hcm.2.2.2 τ.toRingHom x
  rw [h1, h2, star_star]
end PI.OmLocU.Orb
