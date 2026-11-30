-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.rho_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:15:03.43623+00:00
-- url     : https://prove2.me/submissions/34535c40-9618-4fff-a841-3355cef92872

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_99.hex_ea.Thm_Formalism_FourierDecayAlt_P_Mx3_tyInterlaces
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_6a.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx4_tyInterlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (P : M.Par) (hP : P.OK) (π σ : M.Ty P) {i j : ℕ} (hi : i ∈ Icc 1 (P.k - 1))
    (hj : j ∈ Icc 1 (P.k - 1)) (hij : i < j) : M.rho P π j < M.rho P σ i := by
  have hIπ := Mx3.tyInterlaces P hP π
  have hIσ := Mx3.tyInterlaces P hP σ
  have o := (Mx3.ord P.k P.u P.u' (M.rho P π) hIπ i hi).2.2.2 j hj hij
  have b := hIσ i hi
  linarith [o.1, b.2.2.1]
end Formalism.FourierDecayAlt.P.NFx3
