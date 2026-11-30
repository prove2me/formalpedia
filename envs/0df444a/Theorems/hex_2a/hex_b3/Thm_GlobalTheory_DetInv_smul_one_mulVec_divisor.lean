-- Prove2me | Theorems.hex_2a.hex_b3.Thm_GlobalTheory_DetInv_smul_one_mulVec_divisor
-- name    : GlobalTheory.DetInv.smul_one_mulVec_divisor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:30:58.62196+00:00
-- url     : https://prove2.me/theorems/2ab3bdd5-a304-477e-83bf-dcb3f6f499f7
-- title:
--   Det Inv: smul one mul Vec divisor
-- statement:
--   The Det Inv construction uses the smul one mul Vec divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProjectionEigenImage.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProjectionEigenImage.lean#L8-L11

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_3d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionEigenImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.smul_one_mulVec_divisor {R : Type} [CommRing R] {n : ℕ} (c : R) (v : Fin n → R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ v = c • v := by sorry
