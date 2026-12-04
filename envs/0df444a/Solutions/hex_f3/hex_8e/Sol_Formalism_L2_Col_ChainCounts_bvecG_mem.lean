-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.bvecG_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:49:02.012604+00:00
-- url     : https://prove2.me/submissions/9629ba35-6613-45f1-94d6-8379103c6e49

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_9e.hex_45.Thm_Formalism_L2_Col_ChainCounts_intAt_zero
import Theorems.hex_80.hex_2b.Thm_Formalism_L2_Col_ChainCounts_intAt_one
import Theorems.hex_08.hex_62.Thm_Formalism_L2_Col_ChainCounts_mem_sclLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (k₀ n c s : ℕ) :
    LocE.bvecG E (qOf P) k₀ n c s ∈ LocE.lamY P (qOf P) n c fun i => i + 1 := by
  unfold LocE.bvecG LocE.lamY
  rw [mem_sclLat]
  intro l
  have hq := qOf_ne_zero (E := E) P
  rw [Pi.smul_apply, smul_eq_mul]
  unfold Loc.eN
  split_ifs with h
  · rw [h, mul_one, inv_mul_cancel₀ (zpow_ne_zero _ hq)]
    exact intAt_one P
  · rw [mul_zero, mul_zero]
    exact intAt_zero P
end Formalism.L2.Col.ChainCounts
