-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevBd.comm_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:04:02.091271+00:00
-- url     : https://prove2.me/submissions/a36b8416-0654-4712-a547-9526a1ab76b3

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
import Theorems.hex_23.hex_96.Thm_GlobalTheory_CompanionTheory_LevBd_comm_alt_ter
import Theorems.hex_fe.hex_02.Thm_GlobalTheory_CompanionTheory_LevBd_comm_ZA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable {A C : Bool → ι → ι → R} {Sx : ι → ι → Prop} [DecidableRel Sx] {r : Bool} {p q : ι}
variable {D : R}
namespace GlobalTheory.CompanionTheory.LevBd
theorem _root_.solution {Xl : Bool → ι → ι → R}
    (hA : ∀ s a b, D * A s a b - A s a b * D =
      (if b = q then A (xor r s) a p else 0) - (if a = p then A (xor r s) q b else 0))
    (hC : ∀ s a b, D * C s a b - C s a b * D =
      (if q = a then C (xor r s) p b else 0) - (if b = p then C (xor r s) a q else 0))
    (hX : ∀ s a b, D * Xl s a b - Xl s a b * D =
      (if q = a then Xl (xor r s) p b else 0) - (if b = p then Xl (xor r s) a q else 0)) :
    D * (∑ s, ∑ a, ∑ b, (Xl s a b + Wf A C s a b) * A s a b) =
      (∑ s, ∑ a, ∑ b, (Xl s a b + Wf A C s a b) * A s a b) * D := by
  refine comm_ZA hA fun s a b => ?_
  have e : D * (Xl s a b + Wf A C s a b) - (Xl s a b + Wf A C s a b) * D =
      (D * Xl s a b - Xl s a b * D) + (D * Wf A C s a b - Wf A C s a b * D) := by noncomm_ring
  rw [e, hX, comm_alt_ter hA hC]
  split_ifs <;> abel
end GlobalTheory.CompanionTheory.LevBd
