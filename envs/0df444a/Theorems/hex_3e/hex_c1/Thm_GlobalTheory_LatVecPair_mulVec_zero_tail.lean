-- Prove2me | Theorems.hex_3e.hex_c1.Thm_GlobalTheory_LatVecPair_mulVec_zero_tail
-- name    : GlobalTheory.LatVecPair.mulVec_zero_tail
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:27:30.980136+00:00
-- url     : https://prove2.me/theorems/3ec11040-8864-58cc-a9db-c03092da3163
-- title:
--   Lat Vec Pair: mul Vec zero tail
-- statement:
--   The Lat Vec Pair construction uses the mul Vec zero tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L298-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L298-L314

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]

theorem GlobalTheory.LatVecPair.mulVec_zero_tail {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) E)
    (hM : M *ᵥ Pi.single 0 1 = Pi.single 0 1) (y : Fin (k + 1) → E) :
    (M *ᵥ y) 0 = y 0 + (fun b => M 0 b.succ) ⬝ᵥ Fin.tail y ∧
      Fin.tail (M *ᵥ y) = M.submatrix Fin.succ Fin.succ *ᵥ Fin.tail y := by sorry
