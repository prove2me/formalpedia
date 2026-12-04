-- Prove2me | Theorems.hex_31.hex_d9.Thm_P2M_Formalism_L2_SG_Pf_f__big_7bd75e5759fe
-- name    : P2M_Formalism_L2_SG_Pf_f__big_7bd75e5759fe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:04:46.142226+00:00
-- url     : https://prove2.me/theorems/31d9e499-336d-5217-b08f-7fc68454c7ca
-- title:
--   P2 M Formalism L2 SG Pf f  big 7bd75e5759fe: P2 M Formalism L2 SG Pf f  big 7bd75e5759fe
-- statement:
--   The P2 M Formalism L2 SG Pf f  big 7bd75e5759fe construction uses the P2 M Formalism L2 SG Pf f  big 7bd75e5759fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L598-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L598-L599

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

theorem P2M_Formalism_L2_SG_Pf_f__big_7bd75e5759fe (p : Point K N) (h : ∀ b ∈ p.1, b.2 = 1) (a : Fin N) : fσ p a = a := by sorry

alias «Formalism».«L2».«SG».«Pf».«fσ_big» := P2M_Formalism_L2_SG_Pf_f__big_7bd75e5759fe
