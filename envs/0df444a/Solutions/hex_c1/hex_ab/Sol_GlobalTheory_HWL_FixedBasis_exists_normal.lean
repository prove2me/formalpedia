-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.exists_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:41:52.060208+00:00
-- url     : https://prove2.me/submissions/ecc48cbc-c7e8-4b11-ac0e-cc878ce174fc

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution {U : Set (GQ l)} (hU : U ∈ nhds (1 : GQ l)) :
    ∃ L : FinExt l, (GK L).Normal ∧ (GK L : Set (GQ l)) ⊆ U := by
  obtain ⟨E, h1, h2, h3⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ_[l] (Om l) U).1 hU
  refine ⟨⟨E, h1⟩, ?_, h3⟩
  change E.fixingSubgroup.Normal
  rw [← IntermediateField.restrictNormalHom_ker]
  infer_instance
end GlobalTheory.HWL.FixedBasis
