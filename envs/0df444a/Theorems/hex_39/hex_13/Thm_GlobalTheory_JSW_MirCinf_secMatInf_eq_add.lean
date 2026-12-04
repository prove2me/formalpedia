-- Prove2me | Theorems.hex_39.hex_13.Thm_GlobalTheory_JSW_MirCinf_secMatInf_eq_add
-- name    : GlobalTheory.JSW.MirCinf.secMatInf_eq_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:10:44.119599+00:00
-- url     : https://prove2.me/theorems/39131ec2-2b10-530b-b410-e323813d3439
-- title:
--   Mir Cinf: sec Mat Inf eq add
-- statement:
--   The Mir Cinf construction uses the sec Mat Inf eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L56-L62

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd
import Definitions.hex_42.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionMatrixInvertibleLevelReduction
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

theorem GlobalTheory.JSW.MirCinf.secMatInf_eq_add (ρ : Fin n) (j : InfinitePlace E → Fin n) (v : Fin n → Cinf E) :
    secMatInf ρ j v = secMatInf ρ j 0 + secLinInf ρ v := by sorry
