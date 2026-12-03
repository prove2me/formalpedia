-- Prove2me | Theorems.hex_36.hex_92.Thm_P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43
-- name    : P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:47:27.333602+00:00
-- url     : https://prove2.me/theorems/36921dd3-d25d-5277-bbda-2f1c102f7bf7
-- title:
--   P2 M Formalism L2 SG Pf At Pt pt Mat apply  531ebdec1b43: P2 M Formalism L2 SG Pf At Pt pt Mat apply  531ebdec1b43
-- statement:
--   The P2 M Formalism L2 SG Pf At Pt pt Mat apply  531ebdec1b43 construction uses the P2 M Formalism L2 SG Pf At Pt pt Mat apply  531ebdec1b43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L384-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L384-L387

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
variable {K : Type} [Zero K] {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43 (w : Point K (r + 1)) (a b : Fin (r + 1)) :
    ptMat w a b = if b = sgF w a then pTau w.1 a.val else 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«AtPt».«ptMat_apply'» := P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43
