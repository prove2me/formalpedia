-- Prove2me | solution 1 for Formalism.L2.G.lamHU_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:25:36.723132+00:00
-- url     : https://prove2.me/submissions/3981f686-01a7-4c8d-bfb5-bedd21fb8c6d

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_95.Thm_Formalism_L2_G_congChar_apply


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
theorem _root_.solution {Z : Type} [CommGroup Z] (H : Subgroup (GL (Fin N) (resV F v))) (lam : H →* Z) (x : HU σE J v spl fr H)
    (g : GL (Fin N) (v.adicCompletionIntegers F))
    (hg : redGL (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) g ∈ H)
    (hx : toFr v spl fr (x : GL (Fin N) (E ⊗[F] v.adicCompletion F)) =
      bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) g) :
    lamHU σE J v spl fr H lam x = lam ⟨_, hg⟩ := by
  have hm : bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) g ∈ HLoc F v H := ⟨g, hg, rfl⟩
  rw [← congChar_apply (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) (algMapV_injective F v) _ _ _ g hg hm]
  show lamHLoc F v H lam _ = _
  unfold lamHLoc
  congr 1
  exact Subtype.ext hx
end Formalism.L2.G
