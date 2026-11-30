-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.la_H_le_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:48.378589+00:00
-- url     : https://prove2.me/submissions/dc48729f-c2fb-42ac-96a8-f7cd6ccba651

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_ba.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_H0_le_twisted_nabla
import Theorems.hex_e0.hex_6a.Thm_Formalism_MainNotions_G_LatticeSystems_la_nablaLTw_le
import Theorems.hex_29.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v))
    (hLv : IsLattice (G.P.W v) Lv) :
    ∀ z ∈ Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv), z ∈ Vsp G.Kf (G.P.lam0 v) := by
  obtain ⟨g, hg, rfl⟩ := hLv
  have hle : Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val (colSpan (G.P.W v) g)) ≤
      (Vsp G.Kf (G.P.lam0 v)).restrictScalars G.O := by
    unfold Hten tensorLat
    rw [Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    apply Submodule.subset_span
    refine ⟨F, fun s => ?_, rfl⟩
    have hanti := kp_lamAt_antitone (G.P.lam0 v) (G.P.dom v) s
    beta_reduce
    rw [if_pos hanti]
    have h1 := hF s
    beta_reduce at h1
    rw [la_extO_G] at h1
    exact la_nablaLTw_le _ _ _ (la_tw_det _ _ _ g hg) _ (H0_le_twisted_nabla _ _ hanti _ (la_tw_det _ _ _ g hg) h1)
  exact fun z hz => hle hz
end Formalism.MainNotions.G.LatticeSystems
