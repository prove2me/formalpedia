-- Prove2me | solution 1 for Formalism.L2.SG.AmpOrbPf.lowest_K_type_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:33.066213+00:00
-- url     : https://prove2.me/submissions/62cfdbdc-595f-4b67-bdca-227e43c22e1c

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_2a.hex_eb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AIsL
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_cb.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothAdd
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_48.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AmpOrbPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.L2.SG.AmpOrbPf
theorem _root_.solution {D : D7} {W : LocW D.R.k D.R.rS} {lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} {A : LocS W}
    (hA : GoodS D lam A) :
    PI.UpqRep.IsLowUnitH D.R.k D.R.rS (epsSH D.R) lam A.σ (((‖A.v0‖⁻¹ : ℝ) : ℂ) • A.v0) := by
  obtain ⟨-, -, -, -, -, hne, ⟨P, hP, hmem⟩, -⟩ := hA
  refine ⟨P, hP, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  · exact Submodule.smul_mem _ _ hmem
end Formalism.L2.SG.AmpOrbPf
