-- Prove2me | solution 1 for GroundTheory.ProfCoh.exact_comp_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:07:38.315207+00:00
-- url     : https://prove2.me/submissions/c23f8f6a-75e6-45d0-8290-db57be51ba25

import Mathlib
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {A B X Y C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup C]
omit [AddCommGroup A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {f : A → B} {g : B →+ X} (hfg : Function.Exact f g) (e : X ≃+ Y) :
    Function.Exact f (e.toAddMonoidHom.comp g) := fun b => by
  rw [← hfg b, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.map_eq_zero_iff]
end GroundTheory.ProfCoh
