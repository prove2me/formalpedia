-- Prove2me | solution 1 for LateralTheory.KummerTheory.InsepPf.res_bij_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:25.887348+00:00
-- url     : https://prove2.me/submissions/d9bb5ab8-dd45-4327-8901-a89bb3198037

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_51.hex_d5.Def_Development_EtaleCohomology_KummerTheory_InsepPf
import Theorems.hex_68.hex_31.Thm_LateralTheory_KummerTheory_InsepPf_res_comp
import Theorems.hex_b4.hex_ae.Thm_LateralTheory_KummerTheory_InsepPf_res_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.InsepPf
namespace LateralTheory.KummerTheory.InsepPf
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) {V U : Scheme.{0}} (e : V ≅ U) :
    Function.Bijective (Sec.res (F := F) e.hom) := by
  refine Function.bijective_iff_has_inverse.2 ⟨Sec.res e.inv, fun x => ?_, fun x => ?_⟩
  · rw [← res_comp, e.inv_hom_id, res_id]
  · rw [← res_comp, e.hom_inv_id, res_id]
end LateralTheory.KummerTheory.InsepPf
