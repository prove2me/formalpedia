-- Prove2me | Theorems.hex_29.hex_53.Thm_GlobalTheory_SliceTwo_mem_levelSub
-- name    : GlobalTheory.SliceTwo.mem_levelSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:58:57.667381+00:00
-- url     : https://prove2.me/theorems/2953a974-d992-5829-86c2-dc1daa0ab814
-- title:
--   Slice Two: mem level Sub
-- statement:
--   The Slice Two construction uses the mem level Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L44-L52

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.SliceTwo.mem_levelSub (hr : r ≤ a) (t : GL (Fin a) (Af E)) (L : Subgroup (GL (Fin a) (Af E)))
    (l : GL (Fin (a - r)) (Af E)) : l ∈ levelSub hr t L ↔ t⁻¹ * blkGL hr (1, l) * t ∈ L := by sorry
