-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.edgeSum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:48:31.288005+00:00
-- url     : https://prove2.me/submissions/1a11c06e-fa6f-46a0-9827-379dc90b80b2

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
omit [Fintype F]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution (Ed : Fin n → Fin n → Prop) [DecidableRel Ed] (hE : ∀ i j, Ed i j → j.val = i.val + 1)
    {x y : GL (Fin n) F} (hx : x ∈ unip F n) (hy : y ∈ unip F n) :
    edgeSum Ed (x * y) = edgeSum Ed x + edgeSum Ed y := by
  unfold edgeSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have := hE i j h
    exact unip_mul_entry hx hy (by omega) fun l h1 h2 => by omega
  · rw [add_zero]
end GlobalTheory.FinGL.Mir
