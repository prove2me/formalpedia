-- Prove2me | Theorems.hex_2a.hex_a0.Thm_GlobalTheory_Honda_KurUnr_norm_eval_sub_eval_le
-- name    : GlobalTheory.Honda.KurUnr.norm_eval_sub_eval_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:53:49.586916+00:00
-- url     : https://prove2.me/theorems/2aa0fdb9-05e1-4f53-8b46-6dfb7139d52b
-- title:
--   Kur Unr: norm eval sub eval le
-- statement:
--   The Kur Unr construction uses the norm eval sub eval le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MaxUnramifiedResidueAlgClosedAndFrobeniusLift.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MaxUnramifiedResidueAlgClosedAndFrobeniusLift.lean#L33-L40

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_d2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnramifiedNearIntegralComplexPadicStatement
import Definitions.hex_79.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MaxUnramifiedResidueAlgClosedAndFrobeniusLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.KurUnr
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.KurUnr.norm_eval_sub_eval_le (f : Polynomial K) (hf : ∀ n, ‖f.coeff n‖ ≤ 1) {y z : K}
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖f.eval y - f.eval z‖ ≤ ‖y - z‖ := by sorry
