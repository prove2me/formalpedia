-- Prove2me | Theorems.hex_3c.hex_e2.Thm_GlobalTheory_JSW_MirCinf_SmoothGrowth_continuous_htInf
-- name    : GlobalTheory.JSW.MirCinf.SmoothGrowth.continuous_htInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:55:32.891994+00:00
-- url     : https://prove2.me/theorems/3ce2db4f-551c-5fc5-8942-3e7d86d24cad
-- title:
--   Smooth Growth: continuous ht Inf
-- statement:
--   The Smooth Growth construction uses the continuous ht Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L46-L48

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
open GlobalTheory.JSW.MirCinf.SmoothGrowth

theorem GlobalTheory.JSW.MirCinf.SmoothGrowth.continuous_htInf : Continuous (htInf : GL (Fin n) (Cinf E) → ℝ) := by sorry
