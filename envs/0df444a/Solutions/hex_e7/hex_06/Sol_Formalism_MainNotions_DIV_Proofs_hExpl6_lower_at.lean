-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.hExpl6_lower_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:42:54.374755+00:00
-- url     : https://prove2.me/submissions/628cbc5e-997e-406d-b29b-3f6353ded02d

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_a1.hex_3b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sum_card_le
import Theorems.hex_9c.hex_60.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_card_lifts
import Theorems.hex_81.hex_82.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_negSZbP_le
import Theorems.hex_ff.hex_5c.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_neg_size_term_le_poly_eighth
import Theorems.hex_d7.hex_18.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L6lo_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
namespace _root_.Formalism.MainNotions.DIV.Proofs
theorem _root_.solution (P5 : ParameterChoice' D L) (hS : SizesAt L) (CTu : ℝ)
    (hTu : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ CTu * D.R.m * L.sc.L) (X : DivX D) (C : ℝ) (u : D.what₂.Word) :
    -(Formalism.BasicNotions.DV.hExpl6 D L X C u + Formalism.BasicNotions.DV.meanE D (fun e => Real.log (X.kapR e))) ≤
      (500 + 2 * |CTu| + 30 * |C|) * szPol L ^ 9 * L.sc.b := by
  obtain ⟨hN, -, hK, -, -, -, hQD, hTT, hLa, -, hBot, -, -, hEta, -, -, hDel, -, -, -, hG, -, -⟩ := hS
  have hP := one_le_szPol L
  have hb := one_le_b L
  have t1 := negSZbP_le hN hK hQD hTT hEta hDel CTu hTu C u
  have t2 : ∑ j ∈ SizeData₂.lifts D, -Formalism.BasicNotions.DV.kernelPlaceMeanBound D L C u j ≤
      szPol L * (300 * szPol L ^ 8 * L.sc.b + 5 * |C| * szPol L ^ 8 * L.sc.b) :=
    sum_card_le (L := L) _ _ _ (by positivity) (card_lifts (L := L))
      fun j hj => neg_size_term_le_poly_eighth P5 hN hK hQD hLa hBot hEta hDel C u j hj
  have t3 : ∑ j ∈ SizeData₂.lifts D, Formalism.BasicNotions.DV.L6lo D L C j ≤
      szPol L * (160 * szPol L ^ 8 * L.sc.b + 6 * |C| * szPol L ^ 8 * L.sc.b) :=
    sum_card_le (L := L) _ _ _ (by positivity) (card_lifts (L := L))
      fun j hj => L6lo_le hN hK hQD hLa hBot hEta hDel hG C j hj
  rw [Finset.sum_neg_distrib] at t2
  have e : Formalism.BasicNotions.DV.hExpl6 D L X C u + Formalism.BasicNotions.DV.meanE D (fun e => Real.log (X.kapR e)) =
      Formalism.BasicNotions.DV.SZbP D L C u + (∑ j ∈ SizeData₂.lifts D, Formalism.BasicNotions.DV.kernelPlaceMeanBound D L C u j) -
        (∑ j ∈ SizeData₂.lifts D, Formalism.BasicNotions.DV.L6lo D L C j) := by
    unfold Formalism.BasicNotions.DV.hExpl6; ring
  rw [e]
  have e2 : szPol L * (300 * szPol L ^ 8 * L.sc.b + 5 * |C| * szPol L ^ 8 * L.sc.b) =
      (300 + 5 * |C|) * szPol L ^ 9 * L.sc.b := by ring
  have e3 : szPol L * (160 * szPol L ^ 8 * L.sc.b + 6 * |C| * szPol L ^ 8 * L.sc.b) =
      (160 + 6 * |C|) * szPol L ^ 9 * L.sc.b := by ring
  rw [e2] at t2; rw [e3] at t3
  have hC := abs_nonneg C
  have h9 : 0 ≤ szPol L ^ 9 * L.sc.b := by positivity
  nlinarith
end _root_.Formalism.MainNotions.DIV.Proofs
end Formalism.MainNotions.DIV.Proofs.HHParts
