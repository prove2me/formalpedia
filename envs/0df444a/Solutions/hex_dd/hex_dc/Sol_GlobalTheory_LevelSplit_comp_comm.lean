-- Prove2me | solution 1 for GlobalTheory.LevelSplit.comp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:32.526367+00:00
-- url     : https://prove2.me/submissions/a4b881a9-87e5-478b-bc4d-a026599a58cc

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_5d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSubgroupOpenNeighbourhood
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelSplit
open scoped Matrix
open GlobalTheory.WeilM
variable {R : Type} [CommRing R] {B : Type} [Ring B] [Algebra R B]
namespace GlobalTheory.LevelSplit
theorem _root_.solution {e : R} (he : e * e = e) (X Y : B) (hY : e • (Y - 1) = Y - 1) :
    ((1 - e) • (X - 1) + 1) * Y = Y * ((1 - e) • (X - 1) + 1) := by
  have h : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h' : e * (1 - e) = 0 := by rw [mul_comm, h]
  have h1 : ((1 - e) • (X - 1)) * (Y - 1) = 0 := by
    rw [← hY, smul_mul_assoc, mul_smul_comm, smul_smul, h, zero_smul]
  have h2 : (Y - 1) * ((1 - e) • (X - 1)) = 0 := by
    rw [← hY, smul_mul_assoc, mul_smul_comm, smul_smul, h', zero_smul]
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  rw [sub_mul, one_mul, sub_eq_zero] at h2
  rw [add_mul, mul_add, h1, h2, one_mul, mul_one]
end GlobalTheory.LevelSplit
