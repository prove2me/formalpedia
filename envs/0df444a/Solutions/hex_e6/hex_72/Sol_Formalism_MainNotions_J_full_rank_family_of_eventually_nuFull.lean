-- Prove2me | solution 1 for Formalism.MainNotions.J.full_rank_family_of_eventually_nuFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:59:33.586109+00:00
-- url     : https://prove2.me/submissions/9b2363c0-43ca-4399-b595-15b31458320a

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).NuFull) : LocalQuadraticParts.FullRankFamily Fm := by
  obtain ⟨x0, hx0⟩ := h
  refine ⟨x0, fun x hx hx1 i => ⟨⟨Fm.nprimeDef x hx1 i, Fm.nuDef x hx1 i, fun p hp => Fm.drop_iff x hx1 i p hp,
    fun w => Fm.fills x hx1 i w⟩, hx0 x hx i⟩⟩
end Formalism.MainNotions.J
