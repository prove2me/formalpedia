-- Prove2me | Theorems.hex_33.hex_e7.Thm_GlobalTheory_Hk_UDia_toNat_emod_lt
-- name    : GlobalTheory.Hk.UDia.toNat_emod_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:52.109342+00:00
-- url     : https://prove2.me/theorems/33e7336d-2482-54c1-8a71-ab3aa8640c88
-- title:
--   UDia: to Nat emod lt
-- statement:
--   The UDia construction uses the to Nat emod lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L110-L112

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.UDia

theorem GlobalTheory.Hk.UDia.toNat_emod_lt {q : ℕ} (hq : 0 < q) (x : ℤ) : (x % (q : ℤ)).toNat < q := by sorry
