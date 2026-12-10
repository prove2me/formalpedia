-- Prove2me | Theorems.hex_0f.hex_6c.Thm_GlobalTheory_Poinc_exists_vecMul_eq_nat_smul
-- name    : GlobalTheory.Poinc.exists_vecMul_eq_nat_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:39:48.999782+00:00
-- url     : https://prove2.me/theorems/0f6c039a-5de1-560c-a254-27a24be6e7ce
-- title:
--   Poinc: exists vec Mul eq nat smul
-- statement:
--   The Poinc construction uses the exists vec Mul eq nat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormBilinFormsEqSumMinimiserValues.lean#L38-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormBilinFormsEqSumMinimiserValues.lean#L38-L73

import Mathlib
import Definitions.hex_8e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmBilinFormEqZeroOfWeightedQuadraticSumLiftsStatement
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormBilinFormsEqSumMinimiserValues
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open Matrix
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.exists_vecMul_eq_nat_smul {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : Matrix ι I ℤ) (hA : ∀ x, A *ᵥ x = 0 → x = 0) (w : I → ℤ) :
    ∃ D : ℕ, 0 < D ∧ ∃ ν : ι → ℤ, ν ᵥ* A = (D : ℤ) • w := by sorry
