-- Prove2me | Theorems.hex_3e.hex_47.Thm_GlobalTheory_SandwichRigid_det_ne_zero_of_mul
-- name    : GlobalTheory.SandwichRigid.det_ne_zero_of_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:08:17.39821+00:00
-- url     : https://prove2.me/theorems/3e47cd10-bf49-5975-9ad4-365641d0cf80
-- title:
--   Sandwich Rigid: det ne zero of mul
-- statement:
--   The Sandwich Rigid construction uses the det ne zero of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumMorphismMatrixCompat.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumMorphismMatrixCompat.lean#L31-L36

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_c1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdOfDvdIterates
import Definitions.hex_8c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumMorphismMatrixCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat Matrix TensorProduct
open GlobalTheory GlobalTheory.SandwichRigid
variable {A : Type} [CommRing A] [IsDomain A]

theorem GlobalTheory.SandwichRigid.det_ne_zero_of_mul {n : ℕ} {a : A} (ha : a ≠ 0) {F G : Matrix (Fin n) (Fin n) A}
    (h : G * F = a • (1 : Matrix (Fin n) (Fin n) A)) : F.det ≠ 0 := by sorry
