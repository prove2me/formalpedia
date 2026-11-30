-- Prove2me | solution 1 for Formalism.L2.G.levC_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:38:49.069917+00:00
-- url     : https://prove2.me/submissions/db1213bb-c1a5-46d1-8556-8dc00027112a

import Definitions.hex_fc.hex_2f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_HostPlacesWeight
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_37.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CastGLApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin k) (Fin k) E)
  (Up : Subgroup (GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
namespace Formalism.L2.G
theorem _root_.solution (hS : HidaSetting p n' W Qq O Kf ι σ j w) (nV r : ℕ) (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ)
    (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = k) (iw : Fin nV → (E →+* Qq)) (fr : Fin nV → GL (Fin k) Qq) (ψ : Up →* Oˣ)
    (y : GL (Fin k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (v : Fin nV) (γ : gamC σE J Up y) :
    castGL hk Qq ((levC σE J Up hS nV r lam0 dom hk iw fr ψ y).act v γ) =
      (fr v)⁻¹ * bc (iw v) (gamMat σE J Up y γ) * fr v := by

  change castGL hk Qq ((castGL hk Qq).symm ((fr v)⁻¹ * bc (iw v) (gamMat σE J Up y γ) * (fr v)⁻¹⁻¹)) = _
  rw [MulEquiv.apply_symm_apply, inv_inv]
end Formalism.L2.G
