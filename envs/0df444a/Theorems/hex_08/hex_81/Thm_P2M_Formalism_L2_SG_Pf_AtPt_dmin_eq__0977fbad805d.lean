-- Prove2me | Theorems.hex_08.hex_81.Thm_P2M_Formalism_L2_SG_Pf_AtPt_dmin_eq__0977fbad805d
-- name    : P2M_Formalism_L2_SG_Pf_AtPt_dmin_eq__0977fbad805d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:13.149203+00:00
-- url     : https://prove2.me/theorems/0881fffb-51e4-5c80-9578-9c7f369b48f3
-- title:
--   P2 M Formalism L2 SG Pf At Pt dmin eq  0977fbad805d: P2 M Formalism L2 SG Pf At Pt dmin eq  0977fbad805d
-- statement:
--   The P2 M Formalism L2 SG Pf At Pt dmin eq  0977fbad805d construction uses the P2 M Formalism L2 SG Pf At Pt dmin eq  0977fbad805d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L1049-L1051
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L1049-L1051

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_L2_SG_Pf_AtPt_dmin_eq__0977fbad805d {m : ℕ} (w : Point D.host.E m) (l : ℕ) : Dmin w l = leadMinorE (ptMat w) l := by sorry

alias «Formalism».«L2».«SG».«Pf».«AtPt».«dmin_eq'» := P2M_Formalism_L2_SG_Pf_AtPt_dmin_eq__0977fbad805d
