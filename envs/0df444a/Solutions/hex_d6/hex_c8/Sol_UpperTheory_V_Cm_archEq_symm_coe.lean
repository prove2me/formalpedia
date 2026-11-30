-- Prove2me | solution 1 for UpperTheory.V.Cm.archEq_symm_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:06:38.435667+00:00
-- url     : https://prove2.me/submissions/835f539c-aee1-4cdb-a5ac-065a0f6e71cf

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Theorems.hex_28.hex_11.Thm_UpperTheory_V_Cm_archEq_toL
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_3d.hex_7a.Thm_UpperTheory_V_Cm_coe_grpEq
import Theorems.hex_43.hex_77.Thm_UpperTheory_V_Fb_coe_grpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Cm.coe_grpEq
attribute [local simp] UpperTheory.V.Fb.coe_grpEq



set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Cm
theorem _root_.solution (z : archGroup E a) :
    (archEq E a).symm ((z : (ArchMatrix E a)ˣ) : ArchMatrix E a) = toL ((grpEq E a).symm z).val := by
  obtain ⟨y, rfl⟩ := (grpEq E a).surjective z
  rw [MulEquiv.symm_apply_apply, coe_grpEq, ← archEq_toL, ContinuousLinearEquiv.symm_apply_apply]
end UpperTheory.V.Cm
