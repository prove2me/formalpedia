-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.e_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:35:55.011283+00:00
-- url     : https://prove2.me/submissions/09c96bf1-e790-4abb-af0d-f21363f24883

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_54.hex_16.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_x_pos
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_f3.hex_70.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_le
import Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__nonneg_dfe184f8f012
import Theorems.hex_d2.hex_0f.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__le_a_62edb3220a0a
import Theorems.hex_b7.hex_a2.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___nonneg_db5b8358a1b4
import Theorems.hex_f4.hex_9d.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___le_9b8f2bfec4c6
import Theorems.hex_63.hex_ca.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_eta_le
import Theorems.hex_a2.hex_14.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_bT_nonneg
import Theorems.hex_4d.hex_3b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_bT_le
import Theorems.hex_4d.hex_15.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_wj_eq
import Theorems.hex_a2.hex_4f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_top_or
import Theorems.hex_05.hex_76.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_Pb_le
import Theorems.hex_c7.hex_78.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_b_le_poly_fifth_mul_b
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hN : SizeN L) (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L) (hEta : SizeEta L)
    (τ : D.what₂.Tau) (q : Fin D.R.m) :
    0 ≤ (((D.hc τ).e q : ℚ) : ℝ) ∧ (((D.hc τ).e q : ℚ) : ℝ) ≤ 4 * szPol L ^ 5 * L.sc.b := by
  rw [← wj_eq]
  have hb := one_le_b L
  have he := eta_le hN hK hEta
  have he0 := L.etaSz_pos.le
  have h5 := b_le_poly_fifth_mul_b (L := L)
  have hPb := Pb_le (L := L) 5 (by norm_num)
  rcases top_or τ with ⟨t, ht⟩ | hnt
  · obtain ⟨w1, w2⟩ := L.win_top (q.1 + 1) (by omega) (by omega) τ t ht
    have hbt := bT_le hK hLa hBot t
    have hbt0 := bT_nonneg (L := L) t
    have hx : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self (b'_nonneg L) L.sc.one_lt_alt.le
    have hx0 : 0 ≤ L.sc.b' / L.sc.x := div_nonneg (b'_nonneg L) (sc_x_pos L).le
    have hb' : L.sc.b' ≤ szPol L * L.sc.b := (b'_le_a L).trans (a_le L hK)
    constructor <;> linarith
  · by_cases hth : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
    · obtain ⟨w1, w2⟩ := L.win_thick (q.1 + 1) (by omega) (by omega) τ hth
      constructor <;> linarith
    · have hthin : D.host.IsThin (D.eTau τ : D.R.GG) := ⟨(D.eTau τ).2, hnt, hth⟩
      obtain ⟨w1, w2⟩ := L.win_thin (q.1 + 1) (by omega) (by omega) τ hthin
      have h1 := w''_nonneg (L := L)
      have h2 : L.sc.w'' D.R.n ≤ szPol L * L.sc.b := (w''_le hN).trans ((b'_le_a L).trans (a_le L hK))
      constructor <;> linarith
end Formalism.MainNotions.DIV.Proofs.HHParts
