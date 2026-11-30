-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nuQ_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:27:20.27658+00:00
-- url     : https://prove2.me/submissions/46a9de0e-a9d0-4087-9c7e-4297e083c542

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Theorems.hex_b7.hex_d3.Thm_Formalism_MainNotions_DIV_Inh_nuQ_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (i : ℕ) (hi : i < D.R.m) (r s : ℕ) (hrs : r ≤ s) (hs : s < D.R.N i) :
    nuQ D u τ i s ≤ nuQ D u τ i r := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact (nuQ_step D u τ i s hi hs).trans (ih (by omega))
end Formalism.MainNotions.DIV.Inh
