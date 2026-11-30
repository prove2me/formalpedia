-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.neg_size_term_le_poly_eighth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:32:44.907399+00:00
-- url     : https://prove2.me/submissions/4833ed8b-dc02-42b7-a8ea-a832d81b372e

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_d7.hex_54.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_N_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_fe.hex_2e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_La_bounds
import Theorems.hex_a7.hex_35.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_pow_mono_P
import Theorems.hex_50.hex_f3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_kerPlace_lower
import Theorems.hex_a1.hex_3b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sum_card_le
import Theorems.hex_33.hex_dc.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_card_Tau
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
theorem _root_.solution (P5 : ParameterChoice' D L) (hN : SizeN L) (hK : SizeK L) (hQD : SizeQD L) (hLa : SizeLa L)
    (hBot : SizeBot L) (hEta : SizeEta L) (hDel : SizeDel L) (C : ℝ) (u : D.what₂.Word) (j : ℕ)
    (hj : j ∈ SizeData₂.lifts D) :
    -Formalism.BasicNotions.DV.kernelPlaceMeanBound D L C u j ≤ 300 * szPol L ^ 8 * L.sc.b + 5 * |C| * szPol L ^ 8 * L.sc.b := by
  have hjm : j ≤ D.R.m := (Finset.mem_Icc.1 hj).2
  have hP := one_le_szPol L
  have hb := one_le_b L
  obtain ⟨La0, La1⟩ := La_bounds hN hK hQD
  have hk : ∀ ρ ∈ (Finset.univ : Finset D.what₂.Tau), -Formalism.BasicNotions.DV.kerPlace D L u j ρ ≤ 300 * szPol L ^ 7 * L.sc.b :=
    fun ρ _ => by linarith [kerPlace_lower P5 hN hK hQD hLa hBot hEta hDel u j hjm ρ]
  have s := sum_card_le (L := L) _ _ _ (by positivity) (card_Tau (L := L)) hk
  rw [Finset.sum_neg_distrib] at s
  have hNP := N_le L; have hfP := f_le L; have hmP := m_le L; have hLP := L_le L
  have hL0 := (sc_L_pos L).le
  have q1 : (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La ≤ szPol L * szPol L ^ 2 * (4 * szPol L) := by gcongr
  have q2 : (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * L.sc.L ≤
      szPol L * szPol L ^ 3 * szPol L ^ 2 * szPol L := by gcongr
  have a1 : -(C * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La) ≤ |C| * (szPol L * szPol L ^ 2 * (4 * szPol L)) := by
    have q0 : 0 ≤ (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La := mul_nonneg (by positivity) La0
    calc _ = -(C * ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La)) := by ring
      _ ≤ |C * ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La)| := neg_le_abs _
      _ = |C| * ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La) := by rw [abs_mul, abs_of_nonneg q0]
      _ ≤ _ := mul_le_mul_of_nonneg_left q1 (abs_nonneg _)
  have a2 : -(C * (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * L.sc.L) ≤
      |C| * (szPol L * szPol L ^ 3 * szPol L ^ 2 * szPol L) := by
    have q0 : 0 ≤ (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * L.sc.L := mul_nonneg (by positivity) hL0
    calc _ = -(C * ((D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * L.sc.L)) := by ring
      _ ≤ |C * ((D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * L.sc.L)| := neg_le_abs _
      _ = |C| * ((D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * L.sc.L) := by rw [abs_mul, abs_of_nonneg q0]
      _ ≤ _ := mul_le_mul_of_nonneg_left q2 (abs_nonneg _)
  have e1 : szPol L * (300 * szPol L ^ 7 * L.sc.b) = 300 * szPol L ^ 8 * L.sc.b := by ring
  have e2 : szPol L * szPol L ^ 2 * (4 * szPol L) = 4 * szPol L ^ 4 := by ring
  have e3 : szPol L * szPol L ^ 3 * szPol L ^ 2 * szPol L = szPol L ^ 7 := by ring
  have p4 : szPol L ^ 4 ≤ szPol L ^ 8 * L.sc.b := by
    have := pow_mono_P (L := L) (a := 4) (b := 8) (by norm_num)
    have : 0 ≤ szPol L ^ 8 := by positivity
    nlinarith
  have p7 : szPol L ^ 7 ≤ szPol L ^ 8 * L.sc.b := by
    have := pow_mono_P (L := L) (a := 7) (b := 8) (by norm_num)
    have : 0 ≤ szPol L ^ 8 := by positivity
    nlinarith
  have hC := abs_nonneg C
  unfold Formalism.BasicNotions.DV.kernelPlaceMeanBound
  rw [e2] at a1; rw [e3] at a2
  nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts
