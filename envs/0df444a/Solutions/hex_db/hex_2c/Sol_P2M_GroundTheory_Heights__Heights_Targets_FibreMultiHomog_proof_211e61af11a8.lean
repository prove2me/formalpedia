-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_FibreMultiHomog_proof_211e61af11a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T17:27:58.544317+00:00
-- url     : https://prove2.me/submissions/55f7fe23-e271-4dd2-aa18-7f2fba944352

import Mathlib
import Definitions.hex_9b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_FibreMultiHomog
import Definitions.hex_ba.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LiftZComponent
import Definitions.hex_40.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreMultiHomog
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_bd.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_aeval_liftZ_4942534c525a
import Theorems.hex_60.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_component_map_472fbc4efe30
import Theorems.hex_3c.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_exists_clear_79d57326ea96
import Theorems.hex_bd.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreMultiHomogeneous_liftZ_component_512f388a805f
import Theorems.hex_32.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_isHomogeneous_of_isMultiHomogIdeal
import Theorems.hex_7f.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cyc_isMultiHomogIdeal_of_isHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
  GroundTheory.Heights₂.Heights.Inter.FibreMultiHomogeneous
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace GroundTheory.Heights₂.Heights.Targets
namespace FibreMultiHomog
theorem _root_.solution : FibreMultiHomog.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' G hv hP
  classical
  refine cyc_isMultiHomogIdeal_of_isHomogeneous fun k n f hf => ?_
  rw [show (DirectSum.decompose (weightedHomogeneousSubmodule G.Φ (cycBlockWt k)) f n : MvPolynomial _ G.Φ) =
    weightedHomogeneousComponent (cycBlockWt k) n f from MvPolynomial.decompose'_apply _ _ f n]
  obtain ⟨b, hb, F, e⟩ := exists_clear G f
  rw [fibreIdeal, RingHom.mem_ker] at hf ⊢
  have hF : liftZ κ v F ∈ P' := by
    rw [← G.genericFibre_ker_target, RingHom.mem_ker, aeval_liftZ, ← e, map_mul, aeval_C]
    simp [hf]
  have hc : weightedHomogeneousComponent (cycBlockWt k.1) n (liftZ κ v F) ∈ P' := by
    have hH := cyc_isHomogeneous_of_isMultiHomogIdeal hP k.1
    have := hH n hF
    rwa [show (DirectSum.decompose (weightedHomogeneousSubmodule ℤ (cycBlockWt k.1)) (liftZ κ v F) n : MRing ι') =
      weightedHomogeneousComponent (cycBlockWt k.1) n (liftZ κ v F) from
        MvPolynomial.decompose'_apply _ _ (liftZ κ v F) n] at this
  rw [liftZ_component hv, ← G.genericFibre_ker_target, RingHom.mem_ker, aeval_liftZ, ← component_map, ← e,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at hc
  exact (mul_eq_zero.1 hc).resolve_left ((map_ne_zero _).2 hb)
end FibreMultiHomog
end GroundTheory.Heights₂.Heights.Targets
