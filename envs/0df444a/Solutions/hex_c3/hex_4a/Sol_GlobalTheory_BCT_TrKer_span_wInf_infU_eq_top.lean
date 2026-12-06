-- Prove2me | solution 1 for GlobalTheory.BCT.TrKer.span_wInf_infU_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:34:27.600519+00:00
-- url     : https://prove2.me/submissions/e6afcf73-e35f-4f6b-877b-bcc973521a60

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightRepresentationIrreducible
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleTensorCoefficientUniversalStatement
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpanRangeEqTopOfIsIrreducible
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_32.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanInfinitePlacesWeightRepresentationEqTop
import Theorems.hex_dd.hex_af.Thm_GlobalTheory_BCT_TrKer_isIrreducible_wInfU
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7d.hex_30.Thm_GlobalTheory_ClassFin_span_range_eq_top_of_isIrreducible
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.BCT.TrKer
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (lam : InfinitePlace E → DomWeight n),
    Submodule.span ℂ (Set.range fun x : infU E n => wInf lam (x : UA E n)) = ⊤ := by
  intro E _ _ _ n lam
  exact GlobalTheory.ClassFin.span_range_eq_top_of_isIrreducible (infU E n) (Wsp lam) (wInfU lam) (isIrreducible_wInfU lam)
end GlobalTheory.BCT.TrKer
