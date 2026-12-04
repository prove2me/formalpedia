-- Prove2me | Theorems.hex_12.hex_ae.Thm_P2M_Formalism_L2_SG_Pf_ptMat_f__a071077faeff
-- name    : P2M_Formalism_L2_SG_Pf_ptMat_f__a071077faeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:55:37.07173+00:00
-- url     : https://prove2.me/theorems/12ae7abd-c8c7-534d-b7b9-2981c295ce5f
-- title:
--   P2 M Formalism L2 SG Pf pt Mat f  a071077faeff: P2 M Formalism L2 SG Pf pt Mat f  a071077faeff
-- statement:
--   The P2 M Formalism L2 SG Pf pt Mat f  a071077faeff construction uses the P2 M Formalism L2 SG Pf pt Mat f  a071077faeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L304-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L304-L306

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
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
variable {K : Type} [Field K] {N : ℕ}

theorem P2M_Formalism_L2_SG_Pf_ptMat_f__a071077faeff (p : Point K N) (a b : Fin N) : ptMat p a b = if b = fσ p a then pv p.1 a else 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«ptMat_fσ» := P2M_Formalism_L2_SG_Pf_ptMat_f__a071077faeff
