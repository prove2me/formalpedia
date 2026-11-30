-- Prove2me | Theorems.hex_2a.hex_b7.Thm_GlobalTheory_T_inv_le_sizeQ_above_orthogonal_saturated
-- name    : GlobalTheory.T.inv_le_sizeQ_above_orthogonal_saturated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:47:11.919646+00:00
-- url     : https://prove2.me/theorems/2ab72bc8-83fa-48b9-8314-d08d67863d52
-- title:
--   T: inv le size Q above orthogonal saturated
-- statement:
--   The T construction uses the inv le size Q above orthogonal saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvLeSizeQAboveOrthogonalSaturatedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvLeSizeQAboveOrthogonalSaturatedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_66.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturated
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturatedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inv_le_sizeQ_above_orthogonal_saturated : ∀ (I : AutInst) (x : I.GA) (R : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hi : ℝ), IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) R → 0 < hi → largestSize (bas I) (frm I x) R ≤ hi → ∀ N, perpIn I x R < N → N ≤ lamX I x → hi⁻¹ ≤ sizeQ (bas I) (frm I x) N (perpIn I x R) := by sorry
