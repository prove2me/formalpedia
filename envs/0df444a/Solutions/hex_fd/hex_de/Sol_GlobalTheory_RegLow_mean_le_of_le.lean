-- Prove2me | solution 1 for GlobalTheory.RegLow.mean_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:34.716987+00:00
-- url     : https://prove2.me/submissions/7c3da8e3-949f-42e7-9525-5fb1396bbc1a

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightGreenVanishesOffBoundaryStatement
import Definitions.hex_44.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightGreenContinuousOffBoundaryStatement
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerExponentialChartLimitStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricCutoffIntegrableStatement
import Definitions.hex_45.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowStatementOfConstants
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_76.Thm_GlobalTheory_ChernReg_cutoff_nonneg
import Theorems.hex_9e.hex_b4.Thm_GlobalTheory_ChernReg_integrable_cutoff
import Theorems.hex_fa.hex_ef.Thm_GlobalTheory_ChernReg_mass_pos
import Theorems.hex_34.hex_17.Thm_GlobalTheory_HilbertSamuel_Data_ShortFamily_mean
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_ShFam_Pad_CoordAt_const_mul
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_ShFam_Pad_IsBetti_const_mul
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_ShFam_Pad_IsCoord_const_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry MeasureTheory GlobalTheory.ChernReg GlobalTheory.ShFam GlobalTheory.CxPts Filter Topology
open GlobalTheory GlobalTheory.RegLow
namespace GlobalTheory.RegLow
theorem _root_.solution {d : ℕ} {q f : (Fin d → ℂ) → ℝ} (hc : Continuous q) (hh : ∀ (t : ℝ) ξ, q (t • ξ) = t ^ 2 * q ξ)
    (hp : ∀ ξ, ξ ≠ 0 → 0 < q ξ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ ξ, f ξ ≤ M) : mean q f ≤ M := by
  have hm := mass_pos hc hh hp
  rw [mean, div_le_iff₀ hm]
  by_cases hi : Integrable fun ξ => f ξ * GlobalTheory.ChernReg.cutoff (q ξ)
  · rw [← integral_const_mul]
    exact integral_mono hi ((integrable_cutoff hc hh hp).const_mul M) fun ξ =>
      mul_le_mul_of_nonneg_right (hf ξ) (cutoff_nonneg (q ξ)) |>.trans_eq (by ring)
  · rw [integral_undef hi]; positivity
end GlobalTheory.RegLow
