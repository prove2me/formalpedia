-- Prove2me | solution 1 for GlobalTheory.UChart.w_zero_mul_conj_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T04:58:34.924813+00:00
-- url     : https://prove2.me/submissions/7351870c-4b05-4c26-a78e-f1cbb88079fc

import Mathlib
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_USt
import Definitions.hex_99.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationCompleteNormalBaseStatement
import Definitions.hex_c8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionExtensionToUniformisedSemiAbeliaStatement
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationRingActionAdjointCubeBundle
import Definitions.hex_fa.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePrimitiveOfEvenNormDataStatement
import Definitions.hex_cd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsSymmetricOfSymmetryGenerator
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPelUniformisationOfNorm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_aa.hex_9d.Thm_GlobalTheory_CMSpreadCompare_cmHost_bar_halfIntegerGenerator
import Theorems.hex_b7.hex_fd.Thm_GlobalTheory_CM_Test_cmHost_bar_halfIntegerGenerator
import Theorems.hex_90.hex_d4.Thm_GlobalTheory_CompRat_ConjIsometry_cmHost_bar_halfIntegerGenerator
import Theorems.hex_12.hex_31.Thm_GlobalTheory_ConjSplit_cmHost_bar_halfIntegerGenerator
import Theorems.hex_4f.hex_90.Thm_GlobalTheory_FullSiegel_rt_sq
import Theorems.hex_2d.hex_7a.Thm_GlobalTheory_FullSpread_rt_sq
import Theorems.hex_5e.hex_5d.Thm_GlobalTheory_TripleTheta_rt_sq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.UChart
namespace GlobalTheory.UChart
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) :
    H.w0 * H.bar H.w0 = (((H.d + 1) / 4 : ℕ) : 𝓞 E) := by
  obtain ⟨m, hm⟩ : ∃ m, H.d + 1 = 4 * m := ⟨(H.d + 1) / 4, by have := H.d_mod; omega⟩
  have e : (H.d + 1) / 4 = m := by omega
  have hm' : (H.d : 𝓞 E) + 1 = 4 * m := by exact_mod_cast hm
  rw [e, GlobalTheory.HostModel.cmHost_bar_halfIntegerGenerator]
  have h4 : (4 : 𝓞 E) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  linear_combination (-(2 * H.w0 + H.rt - 1)) * H.two_weight_eq_one_add_root - H.rt_sq + hm'
end GlobalTheory.UChart
