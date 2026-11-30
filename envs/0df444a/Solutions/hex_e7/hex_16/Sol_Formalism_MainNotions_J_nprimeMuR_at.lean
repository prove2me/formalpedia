-- Prove2me | solution 1 for Formalism.MainNotions.J.nprimeMuR_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:07.846129+00:00
-- url     : https://prove2.me/submissions/f737e141-f6a5-4b33-a231-c8d9d3fab151

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_c8.hex_31.Thm_Formalism_MainNotions_J_nprimeMu_at
import Theorems.hex_37.hex_6b.Thm_Formalism_MainNotions_J_x_le_Xpp
import Theorems.hex_35.hex_e4.Thm_Formalism_MainNotions_J_log_g_le
import Theorems.hex_72.hex_a4.Thm_Formalism_MainNotions_J_log_d_le
import Theorems.hex_95.hex_d1.Thm_Formalism_MainNotions_J_ne_bot_of_rank_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution (hQD : SizeQD L) (hG : SizeG L) (hdef : DV.NprimeDef D L) (hZ : L.ZeroAbove)
    (hlat : ∀ u, (D.div.Nu u).L.FG ∧ 0 < (D.div.Nu u).rank) (CT CG : ℝ)
    (hT : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ CT * L.sc.X'' D.R.n)
    (hC : ∀ u, Real.log ((D.mem u).C.DGam : ℝ) ≤ CG * L.sc.X'' D.R.n) (u : D.what₂.Word) :
    |(D.div.Nu u).mu - (L.NuH u).mu - ∑ w ∈ L.supp, SizeData₂.sz w (L.sg u w)| ≤
      (2 * (Real.log 4 + 3 + CT + CG)) * L.sc.X'' D.R.n := by
  have hXpp : 0 ≤ L.sc.X'' D.R.n :=
    (lt_trans one_pos L.sc.one_lt_alt).le.trans (x_le_Xpp L.sc D.R)
  have h := nprimeMu_at D L hdef hZ hXpp u (D.div_good.2 u) (hlat u).1
    (ne_bot_of_rank_pos _ (hlat u).2)
  have h1 := hT u
  have h2 := log_g_le L hG 0
  have h3 := log_g_le L hG 1
  have h4 := log_d_le L hQD
  have h5 := hC u
  linarith
end Formalism.MainNotions.J
