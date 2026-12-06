-- Prove2me | solution 2 for GlobalTheory.T.glIntegral_inv_mul_of_lattice_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:10:54.919261+00:00
-- url     : https://prove2.me/submissions/723bd10b-1d2d-41cf-96e5-cb4aa913d062

import Mathlib
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlIntegralInvMulOfLatticeMapEq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ef.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlIntegralInvMulOfLatticeMapEqStatement
import Theorems.hex_0d.hex_c3.Thm_GlobalTheory_SplitHecke_gInt_inv_mul_of_map_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (r : ℕ) (h h' : GL (Fin r) K), (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((h : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) = (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((h' : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) → GlobalTheory.SplitHecke.GInt O (h⁻¹ * h') := by
  first | exact @GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq | exact GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq | (intros; apply GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq <;> assumption)
end _root_.GlobalTheory.T
