-- Prove2me | solution 1 for GlobalTheory.LocTypeExt.imgSpan_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:14.214498+00:00
-- url     : https://prove2.me/submissions/b4105b5e-51f9-4947-bbba-609e33923fc6

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_1a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionSubmoduleFunctionalInjectiveStatement
import Definitions.hex_98.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExists
import Theorems.hex_05.hex_9c.Thm_GlobalTheory_LocTypeExt_imgSpan_le
import Theorems.hex_e7.hex_4f.Thm_GlobalTheory_LocTypeExt_mem_imgSpan
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL GlobalTheory.LocTypeGood
open GlobalTheory GlobalTheory.LocTypeExt
namespace GlobalTheory.LocTypeExt
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (ρ : Representation ℂ G W) (g : G) : ∀ φ ∈ imgSpan π ρ, ρ g φ ∈ imgSpan π ρ := by
  have : imgSpan π ρ ≤ (imgSpan π ρ).comap (ρ g) := imgSpan_le π ρ _ fun T hT v => by
    rw [Submodule.mem_comap, ← hT]
    exact mem_imgSpan π ρ T hT _
  exact fun φ hφ => this hφ
end GlobalTheory.LocTypeExt
