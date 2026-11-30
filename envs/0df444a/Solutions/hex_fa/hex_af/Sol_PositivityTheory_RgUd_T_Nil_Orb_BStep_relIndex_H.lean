-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.BStep.relIndex_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:26:46.645304+00:00
-- url     : https://prove2.me/submissions/813ab61e-c3f8-473c-933e-42f8d55781f8

import Definitions.hex_9a.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_PieceCount
import Definitions.hex_e5.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsCompactSubgroupOf
import Theorems.hex_65.hex_df.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_stab_subgroupOf
import Theorems.hex_99.hex_1b.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_inf_subgroupOf__645e4048c5e7
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4f.hex_00.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMul
import Theorems.hex_13.hex_eb.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMulH
import Theorems.hex_14.hex_81.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcH
import Theorems.hex_80.hex_b3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcSp
import Theorems.hex_99.hex_d7.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_scH
import Theorems.hex_ae.hex_68.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_t2Sp
import Theorems.hex_69.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdH
import Theorems.hex_81.hex_6e.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdSp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker MulAction
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BStep
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] t2Sp lcSp tdSp contSMul lcH tdH scH contSMulH
namespace PositivityTheory.RgUd.T.Nil.Orb.BStep
theorem _root_.solution {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (p : Sp k n)
    {K L : Subgroup (GL (Fin n) k)} (hKG : K ≤ GzS Z) :
    ((L ⊓ stab Z p).relIndex (K ⊓ stab Z p) = ((L.subgroupOf (GzS Z)) ⊓ stabilizer (GzS Z) (toT p)).relIndex
      ((K.subgroupOf (GzS Z)) ⊓ stabilizer (GzS Z) (toT p))) ∧
    L.relIndex K = (L.subgroupOf (GzS Z)).relIndex (K.subgroupOf (GzS Z)) := by
  refine ⟨?_, (Subgroup.relIndex_subgroupOf hKG).symm⟩
  rw [← stab_subgroupOf, ← inf_subgroupOf', ← inf_subgroupOf',
    Subgroup.relIndex_subgroupOf (inf_le_left.trans hKG)]
end PositivityTheory.RgUd.T.Nil.Orb.BStep
