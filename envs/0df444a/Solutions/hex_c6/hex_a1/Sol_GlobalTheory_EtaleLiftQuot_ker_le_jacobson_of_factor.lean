-- Prove2me | solution 1 for GlobalTheory.EtaleLiftQuot.ker_le_jacobson_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:58:07.651758+00:00
-- url     : https://prove2.me/submissions/1de21ff7-7b79-4c4a-9094-3b8fbc0356c9

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_b4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeEtaleLift
import Theorems.hex_ce.hex_8f.Thm_GlobalTheory_mem_jacobson_bot_of_forall_isMaximal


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
open GlobalTheory GlobalTheory.EtaleLiftQuot
open IsLocalRing TensorProduct
namespace GlobalTheory.EtaleLiftQuot
theorem _root_.solution {S T F : Type} [CommRing S] [CommRing T] [FunLike F S T]
    [RingHomClass F S T] (g : F)
    (h : ∀ n : Ideal S, n.IsMaximal → ∃ τ : T →+* S ⧸ n, ∀ x, τ (g x) = Ideal.Quotient.mk n x) :
    RingHom.ker g ≤ (⊥ : Ideal S).jacobson := by
  intro x hx
  refine GlobalTheory.mem_jacobson_bot_of_forall_isMaximal fun n hn ↦ ?_
  obtain ⟨τ, hτ⟩ := h n hn
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hτ, RingHom.mem_ker.1 hx, map_zero]
end GlobalTheory.EtaleLiftQuot
