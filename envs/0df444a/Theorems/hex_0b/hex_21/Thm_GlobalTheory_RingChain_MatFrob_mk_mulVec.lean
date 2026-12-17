-- Prove2me | Theorems.hex_0b.hex_21.Thm_GlobalTheory_RingChain_MatFrob_mk_mulVec
-- name    : GlobalTheory.RingChain.MatFrob.mk_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:16:54.51048+00:00
-- url     : https://prove2.me/theorems/0b21cb00-ed8d-5686-875d-ce36222e6bed
-- title:
--   Mat Frob: mk mul Vec
-- statement:
--   The Mat Frob construction uses the mk mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulAdd.lean#L55-L63

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.RingChain.FrobLin Matrix
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MatFrob
variable {A : Type} [CommRing A] {p : ℕ} {m r m₂ r₂ : ℕ}

theorem GlobalTheory.RingChain.MatFrob.mk_mulVec (S : Submodule A (Fin m₂ → A)) (U : Matrix (Fin m₂) (Fin m) A) (x : Fin m → A) :
    (Submodule.Quotient.mk (U *ᵥ x) : (Fin m₂ → A) ⧸ S) = ∑ i, x i • Submodule.Quotient.mk (fun l => U l i) := by sorry
