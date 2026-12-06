-- Prove2me | solution 1 for GlobalTheory.T.unramifiedVector_gives_localComponent_sphericalVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:04:43.763068+00:00
-- url     : https://prove2.me/submissions/97a5ad0c-af39-48cb-b81c-74b042b533ce

import Mathlib
import Definitions.hex_02.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVectorGivesLocalComponentSphericalVect
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVectorGivesLocalComponentSphericalVectStatement
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_0b.hex_64.Thm_GlobalTheory_BCT_LocUnr_fixed_KL_ne_bot
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → ∀ (w : Pl E) (σ : SmIrr (UL n w)), IsCompU π w σ → IsUnramU π w → fixed σ.ρ (KL n w) ≠ ⊥ := by
  first | exact @GlobalTheory.BCT.LocUnr.fixed_KL_ne_bot | exact GlobalTheory.BCT.LocUnr.fixed_KL_ne_bot | (intros; apply GlobalTheory.BCT.LocUnr.fixed_KL_ne_bot <;> assumption)
end _root_.GlobalTheory.T
