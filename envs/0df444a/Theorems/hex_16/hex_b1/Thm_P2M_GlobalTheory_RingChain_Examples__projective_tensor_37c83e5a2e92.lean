-- Prove2me | Theorems.hex_16.hex_b1.Thm_P2M_GlobalTheory_RingChain_Examples__projective_tensor_37c83e5a2e92
-- name    : P2M_GlobalTheory_RingChain_Examples__projective_tensor_37c83e5a2e92
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:26.44476+00:00
-- url     : https://prove2.me/theorems/16b1c447-a5d7-5b88-b9c1-bb497d46b129
-- title:
--   P2 M Global Theory Ring Chain Examples  projective tensor 37c83e5a2e92: P2 M Global Theory Ring Chain Examples  projective tensor 37c83e5a2e92
-- statement:
--   The P2 M Global Theory Ring Chain Examples  projective tensor 37c83e5a2e92 construction uses the P2 M Global Theory Ring Chain Examples  projective tensor 37c83e5a2e92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L194-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L194-L208

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open GlobalTheory.RingChain.Examples₂
variable {A : Type} [CommRing A]

theorem P2M_GlobalTheory_RingChain_Examples__projective_tensor_37c83e5a2e92 {M : Type} [AddCommGroup M] [Module A M] (d : A) (e : (A ⧸ Ideal.span {d}) ≃ₗ[A] M) :
    Module.Projective (A ⧸ Ideal.span {d}) ((A ⧸ Ideal.span {d}) ⊗[A] M) := by sorry

alias «GlobalTheory».«RingChain».«Examples₂».«projective_tensor» := P2M_GlobalTheory_RingChain_Examples__projective_tensor_37c83e5a2e92
