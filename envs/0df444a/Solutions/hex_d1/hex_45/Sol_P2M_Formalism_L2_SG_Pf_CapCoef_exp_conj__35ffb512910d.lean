-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_CapCoef_exp_conj__35ffb512910d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:49:33.937326+00:00
-- url     : https://prove2.me/submissions/7270f4c0-37d8-47d3-9435-abdb035a7677

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CapCoef
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {P Q : Matrix (Fin n) (Fin n) ℂ}
namespace Formalism.L2.SG.Pf.CapCoef
theorem _root_.solution (hQP : Q * P = 1) (hPQ : P * Q = 1) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    P * NormedSpace.exp ((t : ℂ) • X) * Q = NormedSpace.exp ((t : ℂ) • (P * X * Q)) := by
  have hinvP : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (Matrix.isUnit_det_of_right_inverse hPQ)
  have h := Matrix.exp_conj P ((t : ℂ) • X) hu
  rw [hinvP] at h
  rw [show (t : ℂ) • (P * X * Q) = P * ((t : ℂ) • X) * Q by rw [Matrix.mul_smul, Matrix.smul_mul], h]
end Formalism.L2.SG.Pf.CapCoef
