-- Prove2me | solution 1 for GlobalTheory.BadShare.conv_dirac_sub_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:01:07.413409+00:00
-- url     : https://prove2.me/submissions/c00bfb12-5057-4528-bd15-f2ed6ad0ea83

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExteriorTensorProductConvolutionCalculus
import Definitions.hex_90.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassDivisorBoundStatement
import Definitions.hex_6f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodSquarefreeLabelTuplesWeightGeStatement
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesRepresentationWeightLowerBoundStatement
import Definitions.hex_bc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadLabelTupleWeightLeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
namespace GlobalTheory.BadShare
theorem _root_.solution {G κ : Type} [Group G] [Fintype G] (s : Finset κ) (a : κ → G → ℂ) (b : G → ℂ) (x : G) :
    conv (dirac - ∑ i ∈ s, a i) b x = b x - ∑ i ∈ s, conv (a i) b x := by
  unfold conv dirac
  simp only [Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_eq_single (1 : G)]
  · simp
  · intro y _ hy
    simp [hy]
  · simp
end GlobalTheory.BadShare
