-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.lb_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:54:54.758243+00:00
-- url     : https://prove2.me/submissions/78dea700-2c48-4192-80e7-2d3befe0674d

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_G_LatticeSystems_lb_zpow_sum
import Theorems.hex_44.hex_d3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_tensor
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_9e.hex_e3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_pos
import Theorems.hex_ab.hex_0f.Thm_Formalism_MainNotions_G_LatticeSystems_lb_inj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (hE : RestEdgeLat G v)
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    (∀ P ∈ Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val e.src),
      (algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • P ∈
        Hten G.O (G.P.lam0 v) (fun s => LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val e)) ∧
    (∀ P ∈ Hten G.O (G.P.lam0 v) (fun s => LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val e),
      (algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • P ∈
        Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val e.tgt)) := by
  obtain ⟨gs, hgs, h1, h2, h3⟩ := hE e he
  have hw := ch_w_ne_zero G v
  have hA : ∏ s : Fin (G.P.n' v), algebraMap G.O G.Kf G.P.w ^
      (∑ i : Fin (G.P.m + 1) with i.val < G.P.r, lamAt (G.P.lam0 v) s i) =
      algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v) := lb_zpow_sum _ hw _ _
  have hgD : ∀ s, IsUnit (gs s * lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w)).det := by
    intro s
    rw [Matrix.det_mul]; exact (hgs s).mul (lb_D_det _ _ _ hw)
  constructor
  · intro P hP
    rw [← hA]
    refine lb_tensor G.O G.Kf _ _ _ (fun s F hF => ?_) P hP
    beta_reduce at hF ⊢
    rw [h1] at hF
    rw [h2]
    exact lb_pos G.O G.Kf (lb_inj G v) G.P.m G.P.r _ (kp_lamAt_antitone _ (G.P.dom v) s) G.P.w hw _ (hgs _) F hF
  · intro P hP
    rw [← hA]
    refine lb_tensor G.O G.Kf _ _ _ (fun s F hF => ?_) P hP
    beta_reduce at hF ⊢
    rw [h2] at hF
    rw [h3]
    exact lb_pos G.O G.Kf (lb_inj G v) G.P.m G.P.r _ (kp_lamAt_antitone _ (G.P.dom v) s) G.P.w hw _ (hgD _) F hF
end Formalism.MainNotions.G.LatticeSystems
