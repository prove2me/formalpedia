-- Prove2me | solution 1 for Formalism.L2.G.mem_HU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:55.916311+00:00
-- url     : https://prove2.me/submissions/7c72f5cf-c4cf-4fff-9552-0d3d4b852dde

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
import Theorems.hex_1d.hex_5b.Thm_Formalism_L2_G_toFr_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) (v : HeightOneSpectrum (𝓞 F))
  (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F) (fr : GL (Fin N) (v.adicCompletion F))
namespace Formalism.L2.G
theorem _root_.solution (H : Subgroup (GL (Fin N) (resV F v))) (x : GL (Fin N) (E ⊗[F] v.adicCompletion F)) :
    x ∈ HU σE J v spl fr H ↔ x ∈ UPts σE J (v.adicCompletion F) ∧
      fr⁻¹ * bc ((RingHom.fst _ _).comp spl.toRingHom) x * fr ∈ HLoc F v H := by
  rw [HU, Subgroup.mem_inf, Subgroup.mem_comap, toFr_apply]
end Formalism.L2.G
