-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.block_diag_hermitian_form_disc_seven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:40:49.759976+00:00
-- url     : https://prove2.me/submissions/d2210254-d18a-4fe7-a7b0-f1f15a0ae49f

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution : blk4 h7 = (((area L7 : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℂ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases i; fin_cases j
  by_cases hab : a = b
  · subst hab; simp [blk4, Matrix.one_apply]
  · simp [blk4, Matrix.one_apply, hab]
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
