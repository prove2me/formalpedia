-- Prove2me | solution 1 for GlobalTheory.CobEdges.killCompl_inl_threeGroupsSecondVariables
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:53:17.144852+00:00
-- url     : https://prove2.me/submissions/76fdf664-9205-4174-b134-adbcb82ededc

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {Q : Type} [CommRing Q] {d : ℕ}
namespace GlobalTheory.CobEdges
theorem _root_.solution : (fun i => killCompl (Function.Embedding.inl : Fin d ↪ Fin d ⊕ (Fin d ⊕ Fin d))
    (x2 (R := Q) (d := d) i)) = fun _ => 0 :=
  funext fun _ => killCompl_X_eq_zero (by rintro ⟨j, hj⟩; exact Sum.inl_ne_inr hj)
end GlobalTheory.CobEdges
