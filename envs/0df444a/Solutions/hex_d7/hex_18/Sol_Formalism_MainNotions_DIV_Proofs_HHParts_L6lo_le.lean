-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.L6lo_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:32:42.680991+00:00
-- url     : https://prove2.me/submissions/15018a37-f9e8-4a66-9ef5-6cb0a75576d6

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_95.hex_d3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_nV_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_a7.hex_35.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_pow_mono_P
import Theorems.hex_b6.hex_d7.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_Lprime_bounds
import Theorems.hex_92.hex_cc.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_logHook_le
import Theorems.hex_a1.hex_3b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sum_card_le
import Theorems.hex_33.hex_dc.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_card_Tau
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hQD : SizeQD L) (hLa : SizeLa L) (hBot : SizeBot L)
    (hEta : SizeEta L) (hDel : SizeDel L) (hG : SizeG L) (C : ℝ) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    Formalism.BasicNotions.DV.L6lo D L C j ≤ 160 * szPol L ^ 8 * L.sc.b + 6 * |C| * szPol L ^ 8 * L.sc.b := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hjm : j ≤ D.R.m := (Finset.mem_Icc.1 hj).2
  have hP := one_le_szPol L
  have hb := one_le_b L
  have hk : ∀ ρ ∈ (Finset.univ : Finset D.what₂.Tau),
      Formalism.BasicNotions.DV.logHook (D.R.sigW j).1 (Formalism.BasicNotions.DV.aPlus D j ρ) ≤ 160 * szPol L ^ 7 * L.sc.b :=
    fun ρ _ => logHook_le hN hK hLa hBot hEta hDel j hj1 hjm ρ
  have s := sum_card_le (L := L) _ _ _ (by positivity) (card_Tau (L := L)) hk
  obtain ⟨Lp0, Lp1⟩ := Lprime_bounds hN hK hQD hG
  have hfP := f_le L; have hvP := nV_le L
  have q : (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Formalism.BasicNotions.DV.Lprime D L ≤ szPol L * szPol L ^ 2 * (6 * szPol L ^ 2) := by
    gcongr
  have a1 : -(C * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Formalism.BasicNotions.DV.Lprime D L) ≤ |C| * (szPol L * szPol L ^ 2 * (6 * szPol L ^ 2)) := by
    have q0 : 0 ≤ (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Formalism.BasicNotions.DV.Lprime D L := mul_nonneg (by positivity) Lp0
    calc _ = -(C * ((D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Formalism.BasicNotions.DV.Lprime D L)) := by ring
      _ ≤ |C * ((D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Formalism.BasicNotions.DV.Lprime D L)| := neg_le_abs _
      _ = |C| * ((D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * Formalism.BasicNotions.DV.Lprime D L) := by rw [abs_mul, abs_of_nonneg q0]
      _ ≤ _ := mul_le_mul_of_nonneg_left q (abs_nonneg _)
  have e1 : szPol L * (160 * szPol L ^ 7 * L.sc.b) = 160 * szPol L ^ 8 * L.sc.b := by ring
  have e2 : szPol L * szPol L ^ 2 * (6 * szPol L ^ 2) = 6 * szPol L ^ 5 := by ring
  have p5 : szPol L ^ 5 ≤ szPol L ^ 8 * L.sc.b := by
    have := pow_mono_P (L := L) (a := 5) (b := 8) (by norm_num)
    have : 0 ≤ szPol L ^ 8 := by positivity
    nlinarith
  have hC := abs_nonneg C
  unfold Formalism.BasicNotions.DV.L6lo
  rw [e2] at a1
  nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts
