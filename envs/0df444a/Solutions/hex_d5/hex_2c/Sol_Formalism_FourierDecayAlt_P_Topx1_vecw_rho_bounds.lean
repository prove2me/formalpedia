-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_rho_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:52:45.888619+00:00
-- url     : https://prove2.me/submissions/2eb1bba1-8b52-4f02-b769-21889bd8bfaa

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_b8.hex_11.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_rho_eq
import Theorems.hex_cd.hex_98.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_lo_le_hi
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {Q : M.Par} (h : Q.OK) (π : M.Ty Q) {i : ℕ} (hi : i ∈ Icc 1 (Q.k - 1)) :
    Q.lo i ≤ M.rho Q π i ∧ M.rho Q π i ≤ Q.hi i := by
  obtain ⟨n, hn, he⟩ := vecw_rho_eq π hi
  have g := vecw_lo_le_hi h hi
  have hf : (n : ℝ) ≤ Q.hi i - Q.lo i := by
    have := Nat.floor_le (sub_nonneg.2 g)
    have h2 : (n : ℝ) ≤ (Q.wid i : ℝ) := by exact_mod_cast hn
    unfold M.Par.wid at h2
    linarith
  constructor <;> [ (rw [he]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) ; (rw [he]; linarith) ]
end Formalism.FourierDecayAlt.P.Topx1
