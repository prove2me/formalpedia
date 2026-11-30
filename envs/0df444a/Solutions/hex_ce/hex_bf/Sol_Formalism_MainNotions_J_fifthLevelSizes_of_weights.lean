-- Prove2me | solution 1 for Formalism.MainNotions.J.fifthLevelSizes_of_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:26:55.776558+00:00
-- url     : https://prove2.me/submissions/62ffa1ed-df87-4113-8241-690721cf96b9

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Theorems.hex_ea.hex_80.Thm_Formalism_MainNotions_J_nums_basic
import Theorems.hex_a5.hex_16.Thm_Formalism_MainNotions_J_Wt_top_le
import Theorems.hex_9a.hex_39.Thm_Formalism_MainNotions_J_bTop_eq
import Theorems.hex_cd.hex_12.Thm_Formalism_MainNotions_J_amax_le
import Theorems.hex_e1.hex_d9.Thm_Formalism_MainNotions_J_card_VV_le
import Theorems.hex_b8.hex_df.Thm_Formalism_MainNotions_J_mem_VV_top
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (hN : NumsL D L Cn cL) (hW : WtsL D L Cn) :
    LevelPrimeSizeBounds D L 9 := by
  unfold LevelPrimeSizeBounds
  intro u w _
  obtain ⟨-, hNb, hb'pos, -, -⟩ := nums_basic hcL u hN
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have ha0 : 0 ≤ L.sc.a := by
    unfold Scale.a
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hk0 : (0 : ℝ) ≤ (D.R.k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hak : 0 ≤ L.sc.a / D.R.k := div_nonneg ha0 (Nat.cast_nonneg _)
  have hkN : (D.R.k : ℝ) ≤ L.sc.b' := by
    have h1 : D.R.k ≤ D.R.N D.R.m := Nat.le_add_right _ _
    have h2 : (D.R.k : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast h1
    linarith
  have hamax : (product_first_zeroth_parts.amax D u : ℝ) / D.R.k ≤ 2 * (L.sc.a / D.R.k) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (amax_le hW u) hk0
  have hterm : ∀ v ∈ product_first_zeroth_parts.VV D u w, ((product_first_zeroth_parts.amax D u : ℝ) / D.R.k + 2 * product_first_zeroth_parts.Wt D u ((D.fm u).tauOf w v) + D.R.k +
        (D.fm u).bTop ((D.fm u).tauOf w v)) ≤ 9 * (L.sc.a / D.R.k + L.sc.b') := by
    intro v hv
    have htops := mem_VV_top D u w v hv
    have hWt := Wt_top_le hcL hN hW u _ htops
    have htop : flipTwoThree.IsTop D ((D.fm u).tauOf w v) := by
      unfold topsOf at htops
      exact (Finset.mem_filter.mp htops).2
    have hb2 := ((hW u ((D.fm u).tauOf w v)).2.1 htop).2.2.2.1
    have hbt := bTop_eq D u ((D.fm u).tauOf w v)
    linarith
  calc _ ≤ (product_first_zeroth_parts.VV D u w).card • (9 * (L.sc.a / D.R.k + L.sc.b')) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((product_first_zeroth_parts.VV D u w).card : ℝ) * (9 * (L.sc.a / D.R.k + L.sc.b')) := nsmul_eq_mul _ _
    _ ≤ (D.host.TT.card : ℝ) * (9 * (L.sc.a / D.R.k + L.sc.b')) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact_mod_cast card_VV_le D u w
    _ = 9 * LocalQuadraticParts.nTT D * (L.sc.a / D.R.k + L.sc.b') := by
        unfold LocalQuadraticParts.nTT
        ring
end Formalism.MainNotions.J
