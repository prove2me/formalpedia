-- Prove2me | solution 1 for LateralTheory.E.RelNormPf.integral_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:01:08.449999+00:00
-- url     : https://prove2.me/submissions/c10b490e-b9e4-4e58-b2fb-0b639b1d6610

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
import Theorems.hex_b4.hex_80.Thm_LateralTheory_E_RelNormPf_app_res_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf
namespace LateralTheory.E.RelNormPf
theorem _root_.solution {X T : Scheme.{0}} (c : X ⟶ T) {W V : T.Opens} (h : W ≤ V) (b : Γ(X, c ⁻¹ᵁ V))
    (hb : (c.app V).hom.IsIntegralElem b) :
    (c.app W).hom.IsIntegralElem (X.presheaf.map (homOfLE (c.preimage_mono h)).op b) := by
  obtain ⟨p, hm, hp⟩ := hb
  refine ⟨p.map (T.presheaf.map (homOfLE h).op).hom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have e : (c.app W).hom.comp (T.presheaf.map (homOfLE h).op).hom =
      (X.presheaf.map (homOfLE (c.preimage_mono h)).op).hom.comp (c.app V).hom := by
    ext a; exact app_res_apply c (homOfLE h) a
  rw [e, ← Polynomial.hom_eval₂, hp, map_zero]
end LateralTheory.E.RelNormPf
