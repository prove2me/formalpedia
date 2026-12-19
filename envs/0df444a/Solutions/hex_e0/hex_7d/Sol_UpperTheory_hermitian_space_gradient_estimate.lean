-- Prove2me | solution 1 for UpperTheory.hermitian_space_gradient_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T02:14:34.194284+00:00
-- url     : https://prove2.me/submissions/cde33fcf-0378-482c-a701-2f3289722362

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_9b.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceMomentIdentity
import Definitions.hex_6c.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_TraceFormCauchySchwarzCmDatum
import Definitions.hex_4a.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_MomentBoundOfPointwiseMoments
import Definitions.hex_8b.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometryOfNumbersLatticeEstimate
import Definitions.hex_ce.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceGeometricEstimate
import Definitions.hex_2a.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_HermitianSpaceGradientEstimate
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_41.hex_5d.Thm_UpperTheory_V_Lit_Geo_qf_nonneg
import Theorems.hex_ad.hex_33.Thm_UpperTheory_geometry_of_numbers_lattice_estimate
import Theorems.hex_9b.hex_27.Thm_UpperTheory_hermitian_space_geometric_estimate
import Theorems.hex_48.hex_5f.Thm_UpperTheory_hermitian_space_moment_identity
import Theorems.hex_a8.hex_a1.Thm_UpperTheory_moment_bound_of_pointwise_moments
import Theorems.hex_bf.hex_a5.Thm_UpperTheory_traceForm_cauchy_schwarz_cmDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.Lit.Geo
private theorem gradB_pt {z n W q c : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (h1 : n ^ 2 ≤ z) (h2 : z ≤ W * q) (h3 : z = 0 ∨ c ≤ n) :
    z ≤ W ^ 2 / c ^ 2 * (1 + q) ^ 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  rcases h3 with h | h
  · rw [h]; positivity
  · have hz : c ^ 2 ≤ z := (pow_le_pow_left₀ hc.le h 2).trans h1
    have hz0 : 0 ≤ z := hc2.le.trans hz
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
    have a1 : z * c ^ 2 ≤ z * z := mul_le_mul_of_nonneg_left hz hz0
    have a2 : z * z ≤ (W * q) * (W * q) := mul_self_le_mul_self hz0 h2
    have a3 : q ^ 2 ≤ (1 + q) ^ 2 := by nlinarith
    have a4 : W ^ 2 * q ^ 2 ≤ W ^ 2 * (1 + q) ^ 2 := mul_le_mul_of_nonneg_left a3 (sq_nonneg W)
    nlinarith
end

set_option autoImplicit false
open UpperTheory.V.Lit.Geo
namespace UpperTheory
theorem _root_.solution :
    GradB := by
  intro E _ _ _ a ha L hL
  obtain ⟨N, hN⟩ := UpperTheory.geometry_of_numbers_lattice_estimate E a ha L hL
  obtain ⟨C, hC0, hC⟩ := UpperTheory.moment_bound_of_pointwise_moments N 2
  refine ⟨C, fun g w c hc hsep => ?_⟩
  obtain ⟨hs, hle⟩ := hC _ _ (hN g)
  have hTh : 1 ≤ Th L g := ((UpperTheory.hermitian_space_geometric_estimate E a ha L hL).1 g).1
  have hTh0 : 0 < Th L g := lt_of_lt_of_le one_pos hTh
  have hR := (UpperTheory.traceForm_cauchy_schwarz_cmDatum E a w).2.2
  rw [UpperTheory.hermitian_space_moment_identity E a ha L hL g, div_le_iff₀ hTh0]
  have hK : 0 ≤ qf w ^ 2 / c ^ 2 := by positivity
  have hpt : ∀ v : lat L g, quad (Matrix.vecMulVec w (star w)) (pt (rt g) v.1) * gauss (pt (rt g) v.1) ≤
      qf w ^ 2 / c ^ 2 * ((1 + qf (pt (rt g) v.1)) ^ 2 * Real.exp (-Real.pi * qf (pt (rt g) v.1))) := by
    intro v
    obtain ⟨r1, r2, r3⟩ := hR (pt (rt g) v.1)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (gradB_pt hc (qf_nonneg _) r1 r2 ((hsep v.1 v.2).imp r3 id)) (Real.exp_pos _).le
  have hnn : ∀ v : lat L g, 0 ≤ quad (Matrix.vecMulVec w (star w)) (pt (rt g) v.1) * gauss (pt (rt g) v.1) :=
    fun v => mul_nonneg ((sq_nonneg _).trans (hR _).1) (Real.exp_pos _).le
  have hs2 := hs.mul_left (qf w ^ 2 / c ^ 2)
  have hs1 := Summable.of_nonneg_of_le hnn hpt hs2
  refine (hs1.tsum_le_tsum hpt hs2).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hle hK).trans (le_of_eq ?_)
  change _ * (C * Th L g) = _
  ring
end UpperTheory
