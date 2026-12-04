-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.termValC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:48:15.179449+00:00
-- url     : https://prove2.me/submissions/013979dd-1270-45d6-9e03-d1f710c35bcc

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_94.hex_e9.Thm_Formalism_L2_SG_Pf_RegroupPf_termVal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (h : PhWellDefC) : TermValC := by
  unfold TermValC
  intro D X Y u u' hH
  obtain ⟨hL, -, -, -, -, -, hOI, -, -, -⟩ := hH
  exact termVal_of (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') Y.hK (h D X Y u hL) (h D X Y u' hL) hOI
end Formalism.L2.SG.Pf.RegroupPf
