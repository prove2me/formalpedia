-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.glob_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:44:42.514892+00:00
-- url     : https://prove2.me/submissions/5b6660f8-b37b-4fcf-a395-252b1271ab76

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_76.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfGrp
import Definitions.hex_83.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.StabIntSh
theorem _root_.solution (hLG : LocGlob D) (hNZ : ShapeNZ D) (a b : MatR D) :
    (∀ p, LocEntryShape D p a b) ↔ EntryShape D a b := by
  constructor
  · intro h i j hij
    exact ⟨(hLG _ (hNZ.1 _) _).1 fun p => (h p i j hij).1, (hLG _ (hNZ.1 _) _).1 fun p => (h p i j hij).2.1,
      (hLG _ (hNZ.2 _) _).1 fun p => (h p i j hij).2.2⟩
  · intro h p i j hij
    exact ⟨(hLG _ (hNZ.1 _) _).2 (h i j hij).1 p, (hLG _ (hNZ.1 _) _).2 (h i j hij).2.1 p,
      (hLG _ (hNZ.2 _) _).2 (h i j hij).2.2 p⟩
end Formalism.L2.SG.Pf.StabIntSh
