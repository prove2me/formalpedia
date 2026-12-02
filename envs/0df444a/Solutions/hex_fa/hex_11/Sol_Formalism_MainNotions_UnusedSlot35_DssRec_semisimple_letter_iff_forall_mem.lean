-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot35.DssRec.semisimple_letter_iff_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:14:57.11076+00:00
-- url     : https://prove2.me/submissions/e9a1c056-1e1c-46da-b215-9d4f9d242194

import Theorems.hex_73.hex_3d.Thm_Formalism_MainNotions_UnusedSlot35_DssRec_dssLet_iff_mem
import Mathlib
import Definitions.hex_ca.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionClauses
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot35 Formalism.MainNotions.UnusedSlot35.DssRec
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
theorem solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) :
    Formalism.MainNotions.UnusedSlot35.SemisimpleLetterTheorem D HW F Cm ↔ (Formalism.MainNotions.UnusedSlot35.AdmDss D HW F Cm →
      ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
        DssLetMem ((HW l).W K s LL h)) := by
  constructor
  · intro h hAdm l _ K s LL hG
    have h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W ((HW l).W K s LL hG) :=
      hAdm.2.2.2.1 l K s LL hG
    exact (dssLet_iff_mem _ h9).1 (h hAdm l K s LL hG)
  · intro h hAdm l _ K s LL hG
    have h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W ((HW l).W K s LL hG) :=
      hAdm.2.2.2.1 l K s LL hG
    exact (dssLet_iff_mem _ h9).2 (h hAdm l K s LL hG)
