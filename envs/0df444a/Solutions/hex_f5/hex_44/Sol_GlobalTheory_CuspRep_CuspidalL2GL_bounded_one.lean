-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.bounded_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:05.335503+00:00
-- url     : https://prove2.me/submissions/ee78784f-c26a-4950-acff-d44bc89bd90f

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_CuspRep_CuspidalL2GL_leftInv_latticeGL
import Theorems.hex_34.hex_3a.Thm_GlobalTheory_IdeleCovolume_exists_compact_latticeGL
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.CuspRep.CuspidalL2GL
theorem _root_.solution {φ : Sm E 1} (h : IsCuspForm φ) (h' : ∀ t g, ‖φ.1 (splitCentre E 1 t * g)‖ = ‖φ.1 g‖) :
    ∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C := by
  obtain ⟨K, hK, hcov⟩ := GlobalTheory.IdeleCovolume.exists_compact_latticeGL E
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (ContAut.continuous_of_isOpen_stab E 1 φ h.1.level).continuousOn
  refine ⟨C, fun g => ?_⟩
  obtain ⟨γ, hγ, hk⟩ := hcov g
  exact (leftInv_latticeGL (φ := fun g => ‖φ.1 g‖) (fun γ g => congrArg norm (h.1.left γ g)) h' γ hγ g).symm.trans_le
    (hC _ hk)
end GlobalTheory.CuspRep.CuspidalL2GL
