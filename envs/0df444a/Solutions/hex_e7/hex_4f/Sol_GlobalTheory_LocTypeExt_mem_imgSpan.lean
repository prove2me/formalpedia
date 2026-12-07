-- Prove2me | solution 1 for GlobalTheory.LocTypeExt.mem_imgSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:10:53.01192+00:00
-- url     : https://prove2.me/submissions/cdda89b1-7033-4112-b05d-9baeb23ea07e

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_1a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionSubmoduleFunctionalInjectiveStatement
import Definitions.hex_98.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExists
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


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
    (π : Representation ℂ G V) (ρ : Representation ℂ G W) (T : V →ₗ[ℂ] W) (hT : ∀ g v, T (π g v) = ρ g (T v)) (v : V) :
    T v ∈ imgSpan π ρ :=
  Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem (fun g => LinearMap.ext (hT g)) ⟨v, rfl⟩)
end GlobalTheory.LocTypeExt
