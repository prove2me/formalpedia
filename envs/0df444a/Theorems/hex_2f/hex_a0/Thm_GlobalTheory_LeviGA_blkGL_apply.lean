-- Prove2me | Theorems.hex_2f.hex_a0.Thm_GlobalTheory_LeviGA_blkGL_apply
-- name    : GlobalTheory.LeviGA.blkGL_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:01.942375+00:00
-- url     : https://prove2.me/theorems/2fa03561-0d0d-531c-be27-48b8d0973f6f
-- title:
--   Levi GA: blk GL apply
-- statement:
--   The Levi GA construction uses the blk GL apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkEquivInl.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkEquivInl.lean#L37-L40

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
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
open GlobalTheory GlobalTheory.LeviGA
variable {R S : Type} [CommRing R] [CommRing S] {a r : ℕ}

theorem GlobalTheory.LeviGA.blkGL_apply (h : r ≤ a) (p : GL (Fin r) R × GL (Fin (a - r)) R) (i j : Fin r ⊕ Fin (a - r)) :
    (blkGL h p : Matrix (Fin a) (Fin a) R) (blkEquiv h i) (blkEquiv h j) =
      Matrix.fromBlocks (p.1 : Matrix _ _ R) 0 0 (p.2 : Matrix _ _ R) i j := by sorry
