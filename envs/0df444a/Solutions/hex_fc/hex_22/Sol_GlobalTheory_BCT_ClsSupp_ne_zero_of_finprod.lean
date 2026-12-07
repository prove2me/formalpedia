-- Prove2me | solution 1 for GlobalTheory.BCT.ClsSupp.ne_zero_of_finprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:29:33.39482+00:00
-- url     : https://prove2.me/submissions/40907fe1-fb1c-44ac-8c1c-625fd40f3144

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCharpolyOfTestFunctionNeZeroRegularPlac
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamily
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEq
import Definitions.hex_83.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalFinitenessRegularSemisimpleCentralizStatement
import Definitions.hex_95.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryConjOfCharpolyEqStatement
import Definitions.hex_fb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularRationalPointTestSupportDoubleCosetsFinit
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
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ClsSupp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.BCT.ClsSupp
theorem _root_.solution {S : Set (Pl E)} {g : Pl E → ℂ} (hg : ∀ᶠ w in cofinite, g w = 1)
    (h : ∏ᶠ w ∈ S, g w ≠ 0) : ∀ w ∈ S, g w ≠ 0 := by
  intro w₀ hw₀ h₀
  apply h
  rw [finprod_mem_def]
  refine finprod_eq_zero (S.mulIndicator g) w₀ (by rw [Set.mulIndicator_of_mem hw₀, h₀]) ?_
  show (Function.mulSupport _).Finite
  rw [Set.mulSupport_mulIndicator]
  exact (Filter.eventually_cofinite.1 hg).subset Set.inter_subset_right
end GlobalTheory.BCT.ClsSupp
