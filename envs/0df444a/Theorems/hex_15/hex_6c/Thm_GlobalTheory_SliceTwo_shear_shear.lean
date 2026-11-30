-- Prove2me | Theorems.hex_15.hex_6c.Thm_GlobalTheory_SliceTwo_shear_shear
-- name    : GlobalTheory.SliceTwo.shear_shear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:58:56.904132+00:00
-- url     : https://prove2.me/theorems/156c11ca-32b2-59fe-9fa8-968a1192ac50
-- title:
--   Slice Two: shear shear
-- statement:
--   The Slice Two construction uses the shear shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceContinuousInvariant.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceContinuousInvariant.lean#L122-L128

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_51.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceContinuousInvariant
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
open GlobalTheory GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
variable {R : Type} [CommRing R] {a r : ℕ}

theorem GlobalTheory.SliceTwo.shear_shear (D D' : Matrix (Fin a) (Fin a) R)
    (hD : ∀ i j : Fin a, r ≤ (i : ℕ) → (j : ℕ) < r → D i j = 0)
    (hD' : ∀ i j : Fin a, r ≤ (i : ℕ) → (j : ℕ) < r → D' i j = 0) (h : D * D' = 1) (x : BlockIx a r → R) :
    shear D' (shear D x) = x := by sorry
