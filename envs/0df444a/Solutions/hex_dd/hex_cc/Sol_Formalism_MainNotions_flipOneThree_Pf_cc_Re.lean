-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_Re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:09:42.951025+00:00
-- url     : https://prove2.me/submissions/2c12db8a-48b4-4868-ab28-4a7dd18c8fde

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_bil
import Theorems.hex_2a.hex_41.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_latE
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
variable {X₁ X₂ X : Fin n' → Fin (m + 1) → ℤ}
variable {R}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {μ : Vsp R.Kf X₁ →ₗ[R.Kf] Vsp R.Kf X₂ →ₗ[R.Kf] Vsp R.Kf X} (hμ : IntB R μ)
    (hA : Ar 1 X = Ar 1 X₁ + Ar 1 X₂) (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) :
    ∀ F ∈ Re p R.ι R.σ R.w 1 X₁ e, ∀ z ∈ Re p R.ι R.σ R.w 1 X₂ e, μ F z ∈ Re p R.ι R.σ R.w 1 X e := by
  intro F hF z hz
  have h := cc_bil μ (hμ _ (cc_latE R e he).2.1) hF hz
  rw [← zpow_add₀ R.w_ne, show -Ar 1 X₁ + -Ar 1 X₂ = -Ar 1 X by rw [hA]; ring] at h
  exact h
end Formalism.MainNotions.flipOneThree.Pf
