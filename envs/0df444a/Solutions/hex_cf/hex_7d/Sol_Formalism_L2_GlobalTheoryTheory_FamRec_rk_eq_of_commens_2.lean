-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.rk_eq_of_commens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:00:41.494748+00:00
-- url     : https://prove2.me/submissions/05c3e895-2c70-4eb9-ab41-60411ad50de1

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_2a.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_span_eq_of_commens
import Theorems.hex_f3.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_itD_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hτ : TauNat L) (hC : Commens L) (hNI : ∀ u, L.NuLat u ≤ itD L u) (u : D.what₂.Word) :
    rkK (L.NuLat u) = rkK (DV.MramL D u) := by
  obtain ⟨c, hc, hcM⟩ := (hC u).2
  unfold rkK
  rw [span_eq_of_commens (le_trans (hNI u) (itD_le L hτ u)) hc hcM]
end Formalism.L2.GlobalTheoryTheory.FamRec
