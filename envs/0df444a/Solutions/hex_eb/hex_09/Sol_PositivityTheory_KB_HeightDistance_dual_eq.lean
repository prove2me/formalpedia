-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.dual_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:19:50.319417+00:00
-- url     : https://prove2.me/submissions/467b5565-8dbb-4287-9d6c-b5baf32e8158

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_51.hex_5f.Thm_PositivityTheory_KB_HeightDistance_actL_one_eq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution (x : Gp L N) : dualH (actL x (one L N).1) = hB (tp x) := by
  have key : ∀ (f g : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) hf hg, f = g → mkHS f hf = mkHS g hg := by
    rintro f g hf hg rfl
    rfl
  rw [actL_one_eq]
  apply key
  funext w
  show ((iv x w)ᴴ * iv x w)⁻¹ᵀ = (tp x w)ᴴ * tp x w
  simp only [iv, tp, Matrix.coe_units_inv]
  rw [Matrix.mul_inv_rev, Matrix.inv_inv_of_invertible, Matrix.conjTranspose_nonsing_inv,
    Matrix.inv_inv_of_invertible, Matrix.transpose_mul]
  rfl
end PositivityTheory.KB.HeightDistance
