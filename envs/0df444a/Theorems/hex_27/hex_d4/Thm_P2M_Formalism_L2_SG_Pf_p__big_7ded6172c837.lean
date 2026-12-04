-- Prove2me | Theorems.hex_27.hex_d4.Thm_P2M_Formalism_L2_SG_Pf_p__big_7ded6172c837
-- name    : P2M_Formalism_L2_SG_Pf_p__big_7ded6172c837
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:30.252284+00:00
-- url     : https://prove2.me/theorems/27d4d31a-9a16-50af-a248-fce45196408f
-- title:
--   P2 M Formalism L2 SG Pf p  big 7ded6172c837: P2 M Formalism L2 SG Pf p  big 7ded6172c837
-- statement:
--   The P2 M Formalism L2 SG Pf p  big 7ded6172c837 construction uses the P2 M Formalism L2 SG Pf p  big 7ded6172c837 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L588-L596
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L588-L596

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

theorem P2M_Formalism_L2_SG_Pf_p__big_7ded6172c837 : ∀ bs : List (K × ℕ), (∀ b ∈ bs, b.2 = 1) → ∀ i, pσ bs i = i
  := by sorry

alias «Formalism».«L2».«SG».«Pf».«pσ_big» := P2M_Formalism_L2_SG_Pf_p__big_7ded6172c837
