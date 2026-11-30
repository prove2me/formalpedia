-- Prove2me | solution 1 for Formalism.FG.SolveVAux.lim_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T01:47:21.847912+00:00
-- url     : https://prove2.me/submissions/e30c07e8-acef-413c-998d-f963b64918e1

import Definitions.hex_88.hex_b8.Def_Formalism_FormalGroupWitt_SubstInjectiveV
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Theorems.hex_2a.hex_fc.Thm_Formalism_FG_SolveVAux_seq_succ
import Theorems.hex_05.hex_88.Thm_Formalism_FG_SolveVAux_phi_sub
import Theorems.hex_e4.hex_98.Thm_Formalism_FG_SolveVAux_seq_low
import Theorems.hex_1b.hex_fe.Thm_Formalism_FG_SolveVAux_lim_close
import Theorems.hex_4f.hex_dd.Thm_Formalism_FG_SolveVAux_lim_low

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u v w
open Formalism Formalism.FG Formalism.FG.SolveVAux
open MvPowerSeries
variable {R : Type u} [CommRing R] {ι : Type v} [Finite ι] {τ : Type w}
variable {G : ι → MvPowerSeries τ R} {g : ι → MvPowerSeries ι R}
namespace Formalism.FG.SolveVAux
theorem _root_.solution (hG : ∀ j, Low 1 (G j)) (hg : ∀ j, Low 2 (g j)) (j : ι) :
    phi G g (lim G g) j = lim G g j := by
  ext d
  have h1 := phi_sub (G := G) hg (lim_low hG hg) (seq_low hG hg _) (lim_close hG hg (d.degree + 1)) j d
    (by omega)
  have h2 := lim_close hG hg (d.degree + 2) j d (by omega)
  rw [← seq_succ] at h1
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2]
end Formalism.FG.SolveVAux
