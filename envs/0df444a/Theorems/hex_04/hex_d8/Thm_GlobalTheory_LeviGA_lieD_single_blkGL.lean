-- Prove2me | Theorems.hex_04.hex_d8.Thm_GlobalTheory_LeviGA_lieD_single_blkGL
-- name    : GlobalTheory.LeviGA.lieD_single_blkGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:30:54.375126+00:00
-- url     : https://prove2.me/theorems/04d80acd-aa06-571e-9197-0fd64fa6ae97
-- title:
--   Levi GA: lie D single blk GL
-- statement:
--   The Levi GA construction uses the lie D single blk GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixUnitOpUpperBlockLeviEqZero.lean#L31-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixUnitOpUpperBlockLeviEqZero.lean#L31-L80

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_79.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixUnitOpUpperBlockLeviEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviGA
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.LeviGA.lieD_single_blkGL (hr : r ≤ a) (f : Sm E a)
    (hf : ∀ (x : BlockIx a r → Ad E) (g : GA E a), f.1 (unip x * g) = f.1 g)
    (i j : Fin a) (hi : (i : ℕ) < r) (hj : r ≤ (j : ℕ)) (p : GA E r × GA E (a - r)) (x : Cinf E) :
    lieD (toL (Matrix.single i j x)) f.1 (blkGL hr p) = 0 := by sorry
