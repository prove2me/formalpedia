-- Prove2me | Theorems.hex_34.hex_ee.Thm_P2M_Formalism_L2_SG_Pf_p__nb_142ca1574347
-- name    : P2M_Formalism_L2_SG_Pf_p__nb_142ca1574347
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:56:33.346185+00:00
-- url     : https://prove2.me/theorems/34ee1ad6-01fd-543d-af43-db56f97ad58d
-- title:
--   P2 M Formalism L2 SG Pf p  nb 142ca1574347: P2 M Formalism L2 SG Pf p  nb 142ca1574347
-- statement:
--   The P2 M Formalism L2 SG Pf p  nb 142ca1574347 construction uses the P2 M Formalism L2 SG Pf p  nb 142ca1574347 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L169-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L169-L190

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
variable {K : Type*} [Field K]

theorem P2M_Formalism_L2_SG_Pf_p__nb_142ca1574347 : ∀ (bs : List (K × ℕ)), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) → ∀ i, i + 1 < (bs.map Prod.snd).sum →
    (pσ bs (i + 1) + 1 = pσ bs i ∧ pv bs (i + 1) = pv bs i) ∨ pσ bs i < pσ bs (i + 1)
  := by sorry

alias «Formalism».«L2».«SG».«Pf».«pσ_nb» := P2M_Formalism_L2_SG_Pf_p__nb_142ca1574347
