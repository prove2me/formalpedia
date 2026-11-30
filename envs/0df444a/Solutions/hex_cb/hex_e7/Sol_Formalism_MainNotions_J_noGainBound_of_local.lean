-- Prove2me | solution 1 for Formalism.MainNotions.J.noGainBound_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:44:21.849672+00:00
-- url     : https://prove2.me/submissions/4e6c88b3-195f-4f2e-a756-a8c4006d7ab4

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_cb.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSm
import Definitions.hex_8b.hex_16.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSx
import Theorems.hex_a0.hex_e8.Thm_Formalism_MainNotions_J_sumFE_atG_le
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {K : Consts} {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {C1 C2 : ℝ} (hF : L.FDef)
    (hE : ErrDefs D L Xe lev K ce) (hC1 : 0 ≤ C1) (hC : 2 * C1 ≤ ce.g) (h : Formalism.MainNotions.LiftErrorLocal.PropositionCLatticeBound D L Xe C1 C2) :
    NoGainBoundAtTypePrimes D L := by
  intro u w hw hgm φ hφ F hF1 _
  obtain ⟨i, hwi⟩ : ∃ i : Fin 2, D.what₂.places.resChar w = D.host.g i := by
    rcases Finset.mem_insert.1 hgm with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, Finset.mem_singleton.1 h1⟩
  obtain ⟨y, hy, hv⟩ := h.1 i w hwi u hw (D.what₂.muAt w) φ hφ F hF1
  refine ⟨y, hy, hv.imp id fun hv => ?_⟩
  have he : (0 : ℝ) < (D.what₂.places.ramIdx w : ℝ) := by exact_mod_cast D.what₂.places.ramIdx_pos w
  have h3 := le_trans (sumFE_atG_le hF hE hC1 hC i w hwi u hw) hv
  unfold Formalism.MainNotions.LiftErrorLocal.vG at h3
  unfold ur
  rw [le_div_iff₀ he] at h3
  linarith
end Formalism.MainNotions.J
