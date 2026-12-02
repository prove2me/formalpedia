-- Prove2me | solution 1 for GroundTheory.ProfCoh.cartierDualZModIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:25:15.333201+00:00
-- url     : https://prove2.me/submissions/f3af7e03-c0c5-4639-8ffd-ffda2b84420a

import Mathlib
import Definitions.hex_a9.hex_ff.Def_GroundTheory_ProfiniteCohomology_CartierDualDefs
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual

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
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) : (cartierDualZModIso K L n).hom = cartierDualZModHom K L n :=
  rfl
end GroundTheory.ProfCoh
