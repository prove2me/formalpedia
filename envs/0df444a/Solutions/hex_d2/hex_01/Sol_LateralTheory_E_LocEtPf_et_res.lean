-- Prove2me | solution 1 for LateralTheory.E.LocEtPf.et_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:43:28.545712+00:00
-- url     : https://prove2.me/submissions/aaff5833-24ba-4b09-a7d5-9cb10fc189f3

import Definitions.hex_ec.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_GlobalPf
import Definitions.hex_ef.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_LocEtPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.GlobalPf
open LateralTheory LateralTheory.E LateralTheory.E.LocEtPf
namespace LateralTheory.E.LocEtPf
theorem _root_.solution {X : Scheme.{0}} {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    Et (X.presheaf.map (homOfLE h).op) := by
  have := (𝟙 X : X ⟶ X).etale_appLE hU hV h
  show (X.presheaf.map (homOfLE h).op).hom.Etale
  convert this using 2
  rfl
end LateralTheory.E.LocEtPf
