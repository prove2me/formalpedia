-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.gram_intV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:34:00.435474+00:00
-- url     : https://prove2.me/submissions/9d3d2d35-93ad-41e6-a117-f4e3a19a1e61

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Theorems.hex_82.hex_8f.Thm_Formalism_L2_G_RelativeIndexFlags_gram_entry
import Theorems.hex_99.hex_ef.Thm_Formalism_L2_G_RelativeIndexFlags_hform_incl
import Theorems.hex_3d.hex_12.Thm_Formalism_L2_G_RelativeIndexFlags_latB_col
import Theorems.hex_ee.hex_38.Thm_PI_SelfDualLoc_W_hform_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
  (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (B' : GL (Fin n) E) (hsd : SelfDualAt σ J v (latB B')) (a b : Fin n) :
    inclE (F := F) (v.adicCompletion F)
      ((cT (σ : E →+* E) (B' : Matrix (Fin n) (Fin n) E) * J * (B' : Matrix (Fin n) (Fin n) E)) a b) ∈ intV E v := by
  rw [gram_entry, ← hform_incl]
  exact (hsd _).1 (Submodule.subset_span ⟨_, latB_col B' b, rfl⟩) _ (Submodule.subset_span ⟨_, latB_col B' a, rfl⟩)
end Formalism.L2.G.RelativeIndexFlags
