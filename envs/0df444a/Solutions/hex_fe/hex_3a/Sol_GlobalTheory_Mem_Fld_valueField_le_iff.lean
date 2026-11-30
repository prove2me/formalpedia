-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.valueField_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:46:56.025586+00:00
-- url     : https://prove2.me/submissions/e006ba01-0634-4a1c-b7e6-128fbe7d9b3f

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)
namespace GlobalTheory.Mem.Fld
theorem _root_.solution {χ : HChar E} {s : ℝ} {M : IntermediateField ℚ ℂ} :
    valueField χ s ≤ M ↔ χ.ValuesIn s M.val.toRingHom := by
  rw [valueField, IntermediateField.adjoin_le_iff]
  exact ⟨fun h v hv => ⟨⟨_, h ⟨v, hv, rfl⟩⟩, rfl⟩, fun h z ⟨v, hv, hz⟩ => by
    obtain ⟨y, hy⟩ := h v hv
    exact hz ▸ hy ▸ y.2⟩
end GlobalTheory.Mem.Fld
