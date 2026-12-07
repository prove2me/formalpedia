-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.rv_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:01:07.127978+00:00
-- url     : https://prove2.me/submissions/8e1965ac-89cd-4c8d-9d22-69979ac58fd7

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_a0.hex_36.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_eq
import Theorems.hex_b9.hex_11.Thm_GlobalTheory_CompanionTheory_RatioBase_summable_ge
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_zero
import Theorems.hex_8a.hex_68.Thm_GlobalTheory_CompanionTheory_RatioBase_ge_shift
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
open Classical
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {u : (Fv F v)ˣ} (hu : Valued.v (u : Fv F v) = WithZero.exp (1 : ℤ))
    (e : ℝ) (s : Fv F v) : rv v e s = rv v 0 s + e * rv v e ((u : Fv F v) * s) := by
  rw [rv_eq v e s, (summable_ge v e s).tsum_eq_zero_add, rv_zero, rv_eq v e, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  by_cases h : Ge v (i + 1) s
  · rw [if_pos h, if_pos ((ge_shift hu i s).1 h)]
    ring
  · rw [if_neg h, if_neg (fun h' => h ((ge_shift hu i s).2 h'))]
    ring
end GlobalTheory.CompanionTheory.RatioBase
