-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.log_rdE_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:51.119188+00:00
-- url     : https://prove2.me/submissions/7d488aa3-951f-4146-b147-3322d0362b01

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_a7.hex_b3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_n_pos
import Theorems.hex_4c.hex_a8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_eq
import Theorems.hex_ea.hex_f7.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_q_pos
import Theorems.hex_e1.hex_e7.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_d_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_92.Thm_UpperTheory_Ram_Rd_log_rdE_le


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
theorem _root_.solution (hN : SizeN L) (hQD : SizeQD L) :
    0 ≤ Real.log D.host.rdE ∧ Real.log D.host.rdE ≤ 2 * szPol L := by
  have hq := q_pos hQD; have hd := d_pos hQD
  obtain ⟨-, -, hq2, -, hd2, -, hr1, -⟩ := hQD
  have hn := n_pos hN
  refine ⟨Real.log_nonneg hr1, ?_⟩
  have e1 := UpperTheory.Ram.Rd.log_rdE_le D.host
  have e2 : Real.log (D.R.n : ℝ) ≤ D.R.n := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < D.R.n by positivity); linarith
  have ex : L.sc.x ^ (L.sc.eps / 5 + szTh L) ≤ L.sc.L := by
    unfold Scale.L szTh
    apply Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le
    linarith [L.sc.eps_pos]
  have := f_le L; have := L_le L; rw [f_eq] at *
  linarith
end Formalism.MainNotions.DIV.Proofs.HHParts
