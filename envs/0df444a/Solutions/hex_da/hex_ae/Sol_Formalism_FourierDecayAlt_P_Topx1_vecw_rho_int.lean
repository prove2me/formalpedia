-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_rho_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:10.71345+00:00
-- url     : https://prove2.me/submissions/37830542-6ca7-4905-ae53-fa5a6682e903

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_b8.hex_11.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_rho_eq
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
    ∃ n : ℤ, M.rho Q π i - Q.u 1 - 1 / 2 = n := by
  obtain ⟨N, -, he⟩ := vecw_rho_eq π hi
  rw [Finset.mem_Icc] at hi
  have hi1 : i + 1 ∈ Icc 1 Q.k := by rw [Finset.mem_Icc]; omega
  rw [he]
  unfold M.Par.lo
  rcases max_choice (Q.u (i + 1)) (Q.u' (i + 1)) with hm | hm
  · obtain ⟨a, ha⟩ := h.int_u (i + 1) hi1
    exact ⟨a + N, by rw [hm]; push_cast; linarith⟩
  · obtain ⟨a, ha⟩ := h.int_u' (i + 1) hi1
    exact ⟨a + N, by rw [hm]; push_cast; linarith⟩
end Formalism.FourierDecayAlt.P.Topx1
