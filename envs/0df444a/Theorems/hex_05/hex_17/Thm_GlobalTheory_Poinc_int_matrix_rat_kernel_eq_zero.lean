-- Prove2me | Theorems.hex_05.hex_17.Thm_GlobalTheory_Poinc_int_matrix_rat_kernel_eq_zero
-- name    : GlobalTheory.Poinc.int_matrix_rat_kernel_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:38:49.149508+00:00
-- url     : https://prove2.me/theorems/0517840f-1216-5628-ac1f-e8e831193037
-- title:
--   Poinc: int matrix rat kernel eq zero
-- statement:
--   The Poinc construction uses the int matrix rat kernel eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormBilinFormsEqSumMinimiserValues.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormBilinFormsEqSumMinimiserValues.lean#L20-L36

import Mathlib
import Definitions.hex_8e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmBilinFormEqZeroOfWeightedQuadraticSumLiftsStatement
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormBilinFormsEqSumMinimiserValues
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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

theorem GlobalTheory.Poinc.int_matrix_rat_kernel_eq_zero {ι I : Type} [Fintype ι] [Fintype I] (A : Matrix ι I ℤ)
    (hA : ∀ x, A *ᵥ x = 0 → x = 0) (x : I → ℚ) (hx : A.map (Int.cast : ℤ → ℚ) *ᵥ x = 0) : x = 0 := by sorry
