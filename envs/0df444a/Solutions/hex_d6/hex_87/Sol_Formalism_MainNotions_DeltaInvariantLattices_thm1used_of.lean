-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.thm1used_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:27:16.856558+00:00
-- url     : https://prove2.me/submissions/c1b095a4-7981-4ce8-847b-49afd3e3b5e9

import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    {C : CmpOf D.loc D.locA HW F} (h : thm1 D HW F C) : deltaInvariantLatticeGlobal D HW F C :=
  fun l _ K s LL g => ⟨(h l K s LL g).1.1, (h l K s LL g).2.1, (h l K s LL g).2.2.1,
    (h l K s LL g).2.2.2.1, (h l K s LL g).2.2.2.2.1, (h l K s LL g).2.2.2.2.2.1,
    (h l K s LL g).2.2.2.2.2.2.1, (h l K s LL g).2.2.2.2.2.2.2.1, (h l K s LL g).2.2.2.2.2.2.2.2.1,
    (h l K s LL g).2.2.2.2.2.2.2.2.2.1⟩
end Formalism.MainNotions.DeltaInvariantLattices
