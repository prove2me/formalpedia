-- Prove2me | Theorems.hex_0c.hex_0e.Thm_Formalism_L2_SG_Pf_termLoc_atPtC
-- name    : Formalism.L2.SG.Pf.termLoc_atPtC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:47:23.620369+00:00
-- url     : https://prove2.me/theorems/0c0e3fd8-1a99-5295-abe5-927dd7f8554e
-- title:
--   Pf: term Loc at Pt C
-- statement:
--   The Pf construction uses the term Loc at Pt C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L950-L952
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L950-L952

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.AtPt

theorem Formalism.L2.SG.Pf.termLoc_atPtC {D : D7} (Z : LocDat D) (Y : TermTie D) (u u' : D.what₂.Word) : AtPtC D Z Y u u' := by sorry
