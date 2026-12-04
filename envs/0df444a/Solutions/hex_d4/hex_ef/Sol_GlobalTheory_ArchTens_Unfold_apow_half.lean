-- Prove2me | solution 1 for GlobalTheory.ArchTens.Unfold.apow_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:49.606706+00:00
-- url     : https://prove2.me/submissions/b5d7a861-fb2e-4ab2-a92b-7abcafc7e52e

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
import Theorems.hex_e7.hex_ca.Thm_GlobalTheory_ArchTens_Unfold_nabs_of_isUnif
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchTens GlobalTheory.ArchTens.Unfold
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj GlobalTheory.SumSize Formalism.BasicNotions
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ArchTens.Unfold
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) (r : ℕ) :
    apow ϖ ((r : ℂ) / 2) = (((Real.sqrt (resCard k) : ℝ) : ℂ) ^ r)⁻¹ := by
  have h : apow ϖ (1 / 2) = ((Real.sqrt (resCard k) : ℝ) : ℂ)⁻¹ := by
    rw [apow, nabs_of_isUnif hϖ, ← Complex.ofReal_inv, ← Real.sqrt_inv, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [← inv_pow, ← h, apow, apow, ← Complex.cpow_nat_mul]
  congr 1
  ring
end GlobalTheory.ArchTens.Unfold
