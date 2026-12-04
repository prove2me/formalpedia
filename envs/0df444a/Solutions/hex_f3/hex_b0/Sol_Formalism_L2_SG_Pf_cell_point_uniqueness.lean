-- Prove2me | solution 1 for Formalism.L2.SG.Pf.cell_point_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:41:43.051173+00:00
-- url     : https://prove2.me/submissions/b55ebc35-f29e-4eb6-a390-4d1887ae77ed

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_7c.hex_9a.Thm_Formalism_L2_SG_Pf_cell_move
import Theorems.hex_f6.hex_71.Thm_Formalism_L2_SG_Pf_pt_eq_of_move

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution : CellPointUniq := by
  intro K _ N p p' L U L' U' hL hU hL' hU' e
  obtain ⟨hn, hm, hnm, -, -⟩ := cell_move hL hU hL' hU' e
  exact pt_eq_of_move p p' hn hm hnm
end Formalism.L2.SG.Pf
