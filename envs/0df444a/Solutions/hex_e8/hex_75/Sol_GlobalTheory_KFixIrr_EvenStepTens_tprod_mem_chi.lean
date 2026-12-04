-- Prove2me | solution 1 for GlobalTheory.KFixIrr.EvenStepTens.tprod_mem_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:25.249427+00:00
-- url     : https://prove2.me/submissions/1d69e0dc-7233-41b5-ad57-2629f23489bf

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
import Theorems.hex_bc.hex_dd.Thm_P2M_GlobalTheory_KFixIrr_EvenStepTens_atPl_tprod__258de61c1e3d
import Theorems.hex_19.hex_8c.Thm_GlobalTheory_KFixIrr_mem_chiOne
import Theorems.hex_4f.hex_0d.Thm_GlobalTheory_KFixIrr_mem_chiPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
namespace GlobalTheory.KFixIrr.EvenStepTens
theorem _root_.solution (c : ι → ℚ) (g : ι → Formalism.BasicNotions.TH.Pol P Q R S) (hg : ∀ w, g w ∈ chiOne P Q R S (c w)) :
    PiTensorProduct.tprod ℂ g ∈ chiPart ι P Q R S c := by
  rw [mem_chiPart]
  intro w X hX
  rw [atPl_tprod', (mem_chiOne _ _).1 (hg w) X hX, MultilinearMap.map_update_smul, Function.update_eq_self]
end GlobalTheory.KFixIrr.EvenStepTens
