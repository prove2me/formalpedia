-- Prove2me | Theorems.hex_15.hex_2c.Thm_GlobalTheory_Hk3_SquareDiag_halfSel_add
-- name    : GlobalTheory.Hk3.SquareDiag.halfSel_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:28:08.330356+00:00
-- url     : https://prove2.me/theorems/152ce018-411d-5439-92ff-a2e285be3309
-- title:
--   Square Diag: half Sel add
-- statement:
--   The Square Diag construction uses the half Sel add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompleteSquareDiagonalNegPowUniformizer.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompleteSquareDiagonalNegPowUniformizer.lean#L48-L55

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompleteSquareDiagonalNegPowUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SquareDiag
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n' : ℕ}

theorem GlobalTheory.Hk3.SquareDiag.halfSel_add (h2 : (2 : L) ≠ 0) (a : Fin n' → ℕ) (i j : Fin n') :
    halfSel (L := L) a i j + halfSel a j i = 1 := by sorry
