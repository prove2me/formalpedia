-- Prove2me | Theorems.hex_36.hex_0e.Thm_GlobalTheory_AvgLin_avg_linear_translate_const
-- name    : GlobalTheory.AvgLin.avg_linear_translate_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:03:56.463326+00:00
-- url     : https://prove2.me/theorems/360ecea6-f8f3-50ee-9af2-dcc8751efba2
-- title:
--   Avg Lin: avg linear translate const
-- statement:
--   The Avg Lin construction uses the avg linear translate const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubgroupAverageLinearTranslateConst.lean#L9-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubgroupAverageLinearTranslateConst.lean#L9-L58

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_ed.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliserStatement
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.AvgLin

theorem GlobalTheory.AvgLin.avg_linear_translate_const : ∀ (H : Type) [Group H] (u v : H → ℂ) (c : ℂ) (g : H), (rStab u).index ≠ 0 → (rStab v).index ≠ 0 → avg (u + v) = avg u + avg v ∧ avg (c • u) = c * avg u ∧ avg (fun x => u (g * x)) = avg u ∧ avg (fun _ : H => c) = c := by sorry
