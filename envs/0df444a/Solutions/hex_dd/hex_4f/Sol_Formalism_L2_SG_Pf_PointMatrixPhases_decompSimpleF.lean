-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PointMatrixPhases.decompSimpleF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:13.302842+00:00
-- url     : https://prove2.me/submissions/89fa2d44-7efe-4045-9735-435cda555c97

import Mathlib
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Theorems.hex_35.hex_75.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_sgLoF_mul
import Theorems.hex_bc.hex_48.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_sgUpF_mul
import Theorems.hex_a0.hex_a9.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_simple_eqF
import Theorems.hex_7c.hex_9a.Thm_Formalism_L2_SG_Pf_cell_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PointMatrixPhases
open Formalism.MainNotions.S Formalism.L2.SG.Pf
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf.PointMatrixPhases
theorem _root_.solution (p : Point K N) {L U L' U' : Matrix (Fin N) (Fin N) K} (hL : IsLoUni L) (hU : IsUpUni U)
    (hL' : IsLoUni L') (hU' : IsUpUni U') (e : L * ptMat p * U = L' * ptMat p * U') :
    sgLoF L + sgUpF U = sgLoF L' + sgUpF U' := by
  obtain ⟨hn, hm, hnm, hL1, hU1⟩ := cell_move hL hU hL' hU' e
  have hs := simple_eqF p hn hm hnm
  have h1 : sgLoF L = sgLoF L' + sgLoF (L'⁻¹ * L) := by rw [← sgLoF_mul hL' hn, hL1]
  have h2 : sgUpF U' = sgUpF (U' * U⁻¹) + sgUpF U := by rw [← sgUpF_mul hm hU, hU1]
  rw [h1, h2, hs]; ring
end Formalism.L2.SG.Pf.PointMatrixPhases
