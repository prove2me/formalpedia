-- Prove2me | Theorems.hex_48.hex_77.Thm_GlobalTheory_UnitLemma_ShiftRes_val_inv_pow_mul
-- name    : GlobalTheory.UnitLemma.ShiftRes.val_inv_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:35.24613+00:00
-- url     : https://prove2.me/theorems/4877248d-f92b-5bf1-bd88-ce1f0e0e95af
-- title:
--   Shift Res: val inv pow mul
-- statement:
--   The Shift Res construction uses the val inv pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValResultantCharpolyShiftedUnitAdjoinRoot.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValResultantCharpolyShiftedUnitAdjoinRoot.lean#L137-L143

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_53.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValResultantCharpolyShiftedUnitAdjoinRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ShiftRes

theorem GlobalTheory.UnitLemma.ShiftRes.val_inv_pow_mul {K : UQ} {x y : K.E} (hx : x ≠ 0) (hy : y ≠ 0) (n : ℕ) :
    val K.O ((x ^ n)⁻¹ * y) = val K.O y - n * val K.O x := by sorry
