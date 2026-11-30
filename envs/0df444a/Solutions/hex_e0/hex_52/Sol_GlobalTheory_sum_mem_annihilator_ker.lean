-- Prove2me | solution 1 for GlobalTheory.sum_mem_annihilator_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:04.969336+00:00
-- url     : https://prove2.me/submissions/3585aef4-0b62-4213-9292-c86c929ed73b

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_4d.hex_ed.Thm_GlobalTheory_mem_annihilator_ker_iff
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R : Type*} [CommRing R]
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']
namespace GlobalTheory
theorem _root_.solution {G : Type*} [Group G] [Fintype G] {ε : D →ₐ[R] R} (y : G →* D)
    (hy : ∀ g, ε (y g) = 1) (hspan : Submodule.span R (Set.range y) = ⊤) :
    ∑ g, y g ∈ (RingHom.ker ε).annihilator ∧ ε (∑ g, y g) = Fintype.card G := by
  refine ⟨mem_annihilator_ker_iff.2 fun w => ?_, by simp [hy]⟩
  have hw : w ∈ Submodule.span R (Set.range y) := hspan ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [hy, one_smul, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun g' => by simp
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, ha, hb, map_add, add_smul]
  | smul r a _ ha => rw [smul_mul_assoc, ha, map_smul, smul_assoc]
end GlobalTheory
