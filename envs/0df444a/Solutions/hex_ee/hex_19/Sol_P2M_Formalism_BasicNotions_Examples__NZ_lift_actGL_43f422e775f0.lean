-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_lift_actGL_43f422e775f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:47:34.201797+00:00
-- url     : https://prove2.me/submissions/8fd148f7-a82f-4ed0-85ba-7169c9e5302a

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
import Theorems.hex_89.hex_e8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_e0L_4a584d1de720
import Theorems.hex_3c.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_lift_scalar_da883d6bb72e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
variable (V : Type) [AddCommGroup V] [Module K V]
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ht : THyp H) :
    MonoidAlgebra.lift K (Module.End K V) (G0g (ndG H Lb what₂ h))
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (actGL H K Lb what₂ h V)) (e0L H Lb what₂ h K) = 1 := by
  rw [lift_scalar ((Units.coeHom K).comp (PsiU H K Lb what₂ h)) _ (fun g => by ext x; rfl)]
  show evS (fun g => ((PsiU H K Lb what₂ h g : Kˣ) : K)) _ • (1 : Module.End K V) = 1
  rw [evS_e0L H K Lb what₂ h ht, one_smul]
end Formalism.BasicNotions.Examples₂.NZ
