-- Prove2me | solution 1 for GlobalTheory.T.glIntegral_inv_mul_of_lattice_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:14.422125+00:00
-- url     : https://prove2.me/submissions/fef29966-e2c1-4202-836f-9ef6cd206ded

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
theorem solution : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (r : ℕ) (h h' : GL (Fin r) K), (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((h : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) = (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((h' : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) → GlobalTheory.SplitHecke.GInt O (h⁻¹ * h') := by
  first | exact @GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq | exact GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq | (intros; apply GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq <;> assumption)
