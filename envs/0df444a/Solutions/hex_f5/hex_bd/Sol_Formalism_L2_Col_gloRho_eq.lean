-- Prove2me | solution 1 for Formalism.L2.Col.gloRho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:11.382186+00:00
-- url     : https://prove2.me/submissions/f67d96fc-2b1f-42ce-b1f2-9b694c2f328a

import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_64.hex_e6.Def_Formalism_LocalToGlobal_Columns_TiedGlLoc
import Theorems.hex_79.hex_14.Thm_Formalism_L2_DIV_resS_eq_zero_iff
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
variable (halg : ∀ a : v.adicCompletion F, spl ((1 : E) ⊗ₜ[F] a) = (a, a))
variable (w : Pl E) (hw : ∀ a ∈ w.asIdeal, gloRho v spl halg (oToS F E a) = 0)
namespace Formalism.L2.Col
theorem _root_.solution (s : Formalism.L2.Herm.intAf F E) : gloRho v spl halg s = gloK v spl halg w hw (resS F w s) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (resS F w s)
  have h1 : resS F w (s - oToS F E a) = 0 := by rw [map_sub, resS_oToS, ha, sub_self]
  rw [resS_eq_zero_iff] at h1
  have h2 : idS F w.asIdeal ≤ RingHom.ker (gloRho v spl halg) := by
    unfold idS
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    exact hw b hb
  have h3 : gloRho v spl halg (s - oToS F E a) = 0 := h2 h1
  rw [map_sub, sub_eq_zero] at h3
  rw [h3, ← ha]
  rfl
end Formalism.L2.Col
