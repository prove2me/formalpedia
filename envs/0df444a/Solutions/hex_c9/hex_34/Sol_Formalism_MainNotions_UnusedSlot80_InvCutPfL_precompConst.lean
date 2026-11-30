-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.InvCutPfL.precompConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:39:24.445404+00:00
-- url     : https://prove2.me/submissions/79cd62a8-605a-4095-9996-8918a287ae40

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevCoreOfParts
import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsUnitOfMk
import Definitions.hex_4c.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasicsD
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_4c.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_ReductionZeroOfPrincipalUnit
import Theorems.hex_a8.hex_7d.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_invCutPf_mem_stab
import Theorems.hex_41.hex_9c.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_invCutPf_exists_pow
import Theorems.hex_3a.hex_96.Thm_Formalism_MainNotions_N_Ln03_precomp_apply
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_1a.hex_98.Thm_Formalism_MainNotions_UnusedSlot80_RatAlg_Cop_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.InvCutPfL
open Formalism.MainNotions.N.Ln03 Formalism.MainNotions.UnusedSlot80.InvCut
namespace Formalism.MainNotions.UnusedSlot80.InvCutPfL
theorem _root_.solution : PrecompConst := by
  intro LL _ l _ s S hS f hf
  by_cases h : Nonempty (Rs LL l s)
  · obtain ⟨ζ₀⟩ := h
    refine ⟨f ζ₀, fun ζ => ?_⟩
    have hle : Subgroup.closure S ≤ invCutPf_stab LL l s f :=
      (Subgroup.closure_le _).2 fun a ha => (invCutPf_mem_stab LL l s f a).2 (hf a ha)
    obtain ⟨a, rfl⟩ := invCutPf_exists_pow LL l s ζ₀ ζ
    have ha : precomp LL l s a f = f :=
      (invCutPf_mem_stab LL l s f a).1 (hle (by rw [hS]; exact Subgroup.mem_top a))
    exact (precomp_apply LL l s a f ζ₀).symm.trans (congrFun ha ζ₀)
  · exact ⟨0, fun ζ => (h ⟨ζ⟩).elim⟩
end Formalism.MainNotions.UnusedSlot80.InvCutPfL
