-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.q_g_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:38.151655+00:00
-- url     : https://prove2.me/submissions/7f2dc680-c1db-44d1-b00b-627a94a688b0

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_31.hex_86.Thm_Formalism_MainNotions_BridgeLemma_q_five_le_k
import Theorems.hex_12.hex_86.Thm_Formalism_MainNotions_BridgeLemma_q_one_le_b
import Theorems.hex_9e.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_q_f_le_k

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {g : ℝ} (h : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ g) : 10 * (D.R.f : ℝ) ≤ g := by
  have hk := q_five_le_k D
  have hb := q_one_le_b D large₂
  have hf := q_f_le_k D
  have hy : (5 : ℝ) ≤ D.R.k * large₂.sc.b := by nlinarith
  have h7 : (10 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 7 := by
    calc (10 : ℝ) ≤ 5 ^ 7 := by norm_num
      _ ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 7 := pow_le_pow_left₀ (by norm_num) hy 7
  have h8 : 10 * ((D.R.k : ℝ) * large₂.sc.b) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    have : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 = ((D.R.k : ℝ) * large₂.sc.b) ^ 7 * ((D.R.k : ℝ) * large₂.sc.b) := by ring
    rw [this]
    nlinarith
  nlinarith
end Formalism.MainNotions.BridgeLemma
