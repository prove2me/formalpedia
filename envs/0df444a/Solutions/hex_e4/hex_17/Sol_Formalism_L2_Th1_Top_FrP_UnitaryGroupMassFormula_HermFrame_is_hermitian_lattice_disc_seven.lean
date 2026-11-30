-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.is_hermitian_lattice_disc_seven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:25.983185+00:00
-- url     : https://prove2.me/submissions/b81225ff-f2a1-4d34-9c76-9a3e38c61e3c

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven
import Theorems.hex_dc.hex_0f.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_cmTheta_smul_mem_stdLat
import Theorems.hex_c9.hex_79.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_selfDualBis
import Theorems.hex_2b.hex_fb.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_image_identity_standard_lattice_disc_seven
import Theorems.hex_b2.hex_da.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_relative_index_identity_lattice_disc_seven
import Theorems.hex_df.hex_82.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_isometry_identity_hermitian_disc_seven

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
theorem _root_.solution : IsLatH L7 1 7 h7 (stdLat L7 (Fin 1)) (LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) := by
  refine ⟨isometry_identity_hermitian_disc_seven, selfDualBis, cmTheta_smul_mem_stdLat, ?_, ?_⟩
  · rw [relative_index_identity_lattice_disc_seven]; norm_num
  · rw [image_identity_standard_lattice_disc_seven, relIdx, AddSubgroup.relIndex_self]; norm_num
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
