-- Prove2me | solution 1 for GlobalTheory.ConjValChar.norm_infChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:45:00.755557+00:00
-- url     : https://prove2.me/submissions/46a92612-fe5b-44e7-a079-16dccb179131

import Mathlib
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjugateCmValueCharacterPermutedWeight
import Theorems.hex_f5.hex_a4.Thm_GlobalTheory_ModelChar_norm_argU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CMVal
open GlobalTheory GlobalTheory.ConjValChar
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
namespace GlobalTheory.ConjValChar
theorem _root_.solution (φ : I → E →+* ℂ) (n : I → ℤ) (a : Ideles E) : ‖((infChar φ n a : ℂˣ) : ℂ)‖ = 1 := by
  show ‖((∏ i, _ : ℂˣ) : ℂ)‖ = 1
  rw [Units.coe_prod, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, GlobalTheory.ModelChar.norm_argU, one_zpow]
end GlobalTheory.ConjValChar
