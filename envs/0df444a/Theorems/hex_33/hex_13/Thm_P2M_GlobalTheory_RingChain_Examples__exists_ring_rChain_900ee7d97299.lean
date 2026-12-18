-- Prove2me | Theorems.hex_33.hex_13.Thm_P2M_GlobalTheory_RingChain_Examples__exists_ring_rChain_900ee7d97299
-- name    : P2M_GlobalTheory_RingChain_Examples__exists_ring_rChain_900ee7d97299
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:05.495586+00:00
-- url     : https://prove2.me/theorems/3313fee1-7102-559a-b719-e9dc4dafb388
-- title:
--   P2 M Global Theory Ring Chain Examples  exists ring r Chain 900ee7d97299: P2 M Global Theory Ring Chain Examples  exists ring r Chain 900ee7d97299
-- statement:
--   The P2 M Global Theory Ring Chain Examples  exists ring r Chain 900ee7d97299 construction uses the P2 M Global Theory Ring Chain Examples  exists ring r Chain 900ee7d97299 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L277-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingRChain.lean#L277-L301

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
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

theorem P2M_GlobalTheory_RingChain_Examples__exists_ring_rChain_900ee7d97299 (p : ℕ) [Fact p.Prime] (o : ℕ) : ∃ (A : Type) (_ : CommRing A) (π : A) (γ : ℕ → A)
    (C : RChain p A 1 o π γ A PUnit), (∀ n < o, C.L (n + 1) ≠ C.L n) ∧ C.L o ≠ baseOf π 1 := by sorry

alias «GlobalTheory».«RingChain».«Examples₂».«exists_ring_rChain» := P2M_GlobalTheory_RingChain_Examples__exists_ring_rChain_900ee7d97299
