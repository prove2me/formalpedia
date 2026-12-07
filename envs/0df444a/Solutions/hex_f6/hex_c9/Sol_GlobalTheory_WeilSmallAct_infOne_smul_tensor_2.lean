-- Prove2me | solution 2 for GlobalTheory.WeilSmallAct.infOne_smul_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T13:21:45.108286+00:00
-- url     : https://prove2.me/submissions/d8f609b8-a269-4a11-b5a4-63f7d31b99f9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
import Theorems.hex_97.hex_f0.Thm_GlobalTheory_WeilSmallAct_infOne_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (m : AE F E) :
    infOne F • m = TensorProduct.map (inlA F) LinearMap.id
      (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E) m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [TensorProduct.smul_tmul', Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, smul_eq_mul, infOne_mul]
    rfl
  | add x y hx hy => rw [smul_add, hx, hy, map_add, map_add]
