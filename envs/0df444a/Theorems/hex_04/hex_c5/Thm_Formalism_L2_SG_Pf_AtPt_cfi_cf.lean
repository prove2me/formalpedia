-- Prove2me | Theorems.hex_04.hex_c5.Thm_Formalism_L2_SG_Pf_AtPt_cfi_cf
-- name    : Formalism.L2.SG.Pf.AtPt.cfi_cf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:47:23.458674+00:00
-- url     : https://prove2.me/theorems/04c5cc89-bd30-5023-8f66-f37ae36856c4
-- title:
--   At Pt: cfi cf
-- statement:
--   The At Pt construction uses the cfi cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L525-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L525-L526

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.AtPt.cfi_cf (Z : LocDat D) (p : PlF D) (a : Fin (D.R.rS + 1)) : cfi Z p a * cf Z p a = 1 := by sorry
