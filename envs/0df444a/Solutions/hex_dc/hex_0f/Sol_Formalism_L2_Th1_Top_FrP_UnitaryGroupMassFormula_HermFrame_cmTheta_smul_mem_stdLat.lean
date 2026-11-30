-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.cmTheta_smul_mem_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:38.67051+00:00
-- url     : https://prove2.me/submissions/a4920b13-0f10-47b6-b9b1-dfc9c5c8c5d4

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven
import Theorems.hex_a5.hex_a5.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_period_lattice_disc_seven_first_period
import Theorems.hex_84.hex_f4.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_period_lattice_disc_seven_second_period
import Theorems.hex_e1.hex_5e.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_theta7_sq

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
theorem _root_.solution : ∀ x ∈ stdLat L7 (Fin 1), cmTheta 1 7 • x ∈ stdLat L7 (Fin 1) := by
  intro x hx
  refine (AddSubgroup.mem_pi _).mpr fun i _ => ?_
  obtain ⟨m, k, e⟩ := PeriodPair.mem_lattice.mp ((AddSubgroup.mem_pi _).mp hx i (Set.mem_univ _))
  rw [Pi.smul_apply, smul_eq_mul, ← e, period_lattice_disc_seven_first_period, period_lattice_disc_seven_second_period]
  refine PeriodPair.mem_lattice.mpr ⟨-2 * k, m + k, ?_⟩
  rw [period_lattice_disc_seven_first_period, period_lattice_disc_seven_second_period]
  have := theta7_sq
  push_cast
  linear_combination (-(k : ℂ)) * this
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
