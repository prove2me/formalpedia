-- Prove2me | solution 1 for GlobalTheory.RefTwist.nval_le_add_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:51:21.794967+00:00
-- url     : https://prove2.me/submissions/097ab262-6049-411a-bc09-e5fbffd7ce99

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_d0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentIntegralFramedPointLiesOnStatement
import Definitions.hex_0f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistingSectionMulLatticeValueLeStatement
import Definitions.hex_e1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLocusExponentTwistingSectionMulLe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b0.hex_8f.Thm_Formalism_MainNotions_N_TwAll_nval_zero
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
open GlobalTheory GlobalTheory.RefTwist
namespace GlobalTheory.RefTwist
theorem _root_.solution {T : CDVR} {e n : ℕ} {m s k : ℝ} (he : 0 < e) (hm : 0 < m) (hn : (n : ℝ) = e * m)
    (hs : s ≤ k * m) {a b : T.Fr} (h : nval T.V e b ≤ nval T.V e a + (s : EReal)) :
    nval T.V n b ≤ nval T.V n a + (k : EReal) := by
  by_cases ha : a = 0
  · rw [ha, nval_zero, EReal.top_add_coe]; exact le_top
  rw [nval_of_ne ha, ← EReal.coe_add] at h ⊢
  by_cases hb : b = 0
  · rw [hb, nval_zero] at h; exact absurd h (not_le.2 (EReal.coe_lt_top _))
  rw [nval_of_ne hb, EReal.coe_le_coe_iff] at h ⊢
  have he' : (0 : ℝ) < e := Nat.cast_pos.2 he
  rw [hn, ← div_div, ← div_div, div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
  linarith
end GlobalTheory.RefTwist
