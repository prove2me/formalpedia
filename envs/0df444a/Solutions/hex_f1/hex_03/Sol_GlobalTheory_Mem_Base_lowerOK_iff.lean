-- Prove2me | solution 1 for GlobalTheory.Mem.Base.lowerOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:53.47847+00:00
-- url     : https://prove2.me/submissions/f87b7849-547c-4174-bc31-3c93c558a167

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Theorems.hex_8e.hex_56.Thm_GlobalTheory_Mem_Fld_listField_le_iff
import Theorems.hex_fb.hex_79.Thm_GlobalTheory_Mem_Base_imField_le_KsC
import Theorems.hex_f6.hex_fa.Thm_GlobalTheory_Mem_Base_rootsField_le_KsC
import Theorems.hex_ed.hex_94.Thm_GlobalTheory_Mem_Base_valIn_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Base
open Fld
variable (B : Base)
variable (D : FieldDat B.toPre) (C : Chars B.toPre) (c M : ℕ)
namespace GlobalTheory.Mem.Base
theorem _root_.solution : B.LowerOK D C c M ↔
    listField D C ≤ B.KsC ∧ valueField C.chiPsi 0 ≤ B.fixedCoefficientFieldInComplex ∧ B.RootsIn c M ∧ B.RayInLL := by
  rw [LowerOK, RayIn, valIn_iff, listField_le_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6, h7⟩ => ⟨⟨B.imField_le_KsC, h3, h1, B.rootsField_le_KsC, h4, h7⟩, h5, h6, h2⟩,
    fun ⟨⟨_, h3, h1, _, h4, h7⟩, h5, h6, h2⟩ => ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6, h7⟩⟩
end GlobalTheory.Mem.Base
