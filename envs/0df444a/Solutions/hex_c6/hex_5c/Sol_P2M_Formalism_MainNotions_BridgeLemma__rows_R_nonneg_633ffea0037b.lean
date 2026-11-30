-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_R_nonneg_633ffea0037b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:09.432662+00:00
-- url     : https://prove2.me/submissions/89b48f5b-46b2-46c8-a3b7-6f83fb948de4

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_bd.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae
import Theorems.hex_a6.hex_9d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_P_one_le_2612578d043a
import Theorems.hex_dc.hex_ec.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_XiS_nonneg_ac95e4d503d3
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) :
    0 ≤ rows_R D large₂ u u' c Ch δ s := by
  have hg2 := two_le_gg_of_count_hypotheses h.hH.1
  have hv1 : 1 ≤ D.host.v := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, _⟩ := h.hH.1.1
    exact h19
  have hP1 := rows_P_one_le D large₂ c Ch
  have hτ0 : 0 ≤ (1 + δ) * rDD D u' := mul_nonneg (by linarith [h.hδ]) (rows_rDD_nonneg D u')
  have hGam0 : 0 < GamS D large₂ := by unfold GamS; exact Real.exp_pos _
  have hXiP0 : 0 ≤ XiS D u (rows_P D large₂ c Ch ^ 2) c s := rows_XiS_nonneg D u (by positivity) h.hc s
  have hpi := Real.pi_pos
  have : 0 ≤ gg D := by linarith
  have : 0 ≤ D.host.v := by linarith
  have := h.hc
  unfold rows_R
  positivity
end Formalism.MainNotions.BridgeLemma₂
