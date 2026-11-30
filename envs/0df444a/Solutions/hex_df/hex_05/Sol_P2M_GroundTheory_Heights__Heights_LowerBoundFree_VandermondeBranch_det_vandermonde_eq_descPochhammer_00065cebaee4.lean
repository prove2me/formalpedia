-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_det_vandermonde_eq_descPochhammer_00065cebaee4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:26.323473+00:00
-- url     : https://prove2.me/submissions/f23b9f0f-97d1-4bbd-99df-001208fad834

import Mathlib
import Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
import Definitions.hex_01.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandermondeBranch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Polynomial Finset Equiv
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace VandermondeBranch
theorem _root_.solution {j : ℕ} (w : Fin j → ℚ) :
    (Matrix.vandermonde w).det =
      (Matrix.of (fun r s : Fin j => (descPochhammer ℚ (s : ℕ)).eval (w r))).det :=
  Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde w (fun s => descPochhammer ℚ (s : ℕ))
    (fun _ => descPochhammer_natDegree (R := ℚ) _) (fun _ => monic_descPochhammer (R := ℚ) _)
end VandermondeBranch
end GroundTheory.Heights₂.Heights.LowerBoundFree
