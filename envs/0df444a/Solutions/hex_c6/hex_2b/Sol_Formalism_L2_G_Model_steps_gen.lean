-- Prove2me | solution 1 for Formalism.L2.G.Model.steps_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:38:07.288798+00:00
-- url     : https://prove2.me/submissions/0ea1cec2-055b-4a23-9f58-ae98d696631f

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_fc.hex_4f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LEhwLemmas
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_d8.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_lb_edgeLat_of_basis
import Theorems.hex_44.hex_d3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_tensor
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_G_LatticeSystems_lb_zpow_sum
import Theorems.hex_79.hex_77.Thm_Formalism_MainNotions_G_LatticeSystems_nt_p_eq
import Theorems.hex_22.hex_89.Thm_Formalism_MainNotions_G_LatticeSystems_restEdgeBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV)
    (Φ : (Fin (G.P.m + 1) → ℤ) → Submodule G.O (Fin (G.P.m + 1) → G.Kf) →
      Submodule G.O (MvPolynomial (Fin (G.P.m + 1) × Fin (G.P.m + 1)) G.Kf))
    (hΦ : ∀ (lam : Fin (G.P.m + 1) → ℤ), Antitone lam → ∀ g : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) G.Kf,
      IsUnit g.det → ∀ F ∈ Φ lam (colSpan G.O g),
        (algebraMap G.O G.Kf G.P.w ^ (∑ i : Fin (G.P.m + 1) with i.val < G.P.r, lam i)) • F ∈
          Φ lam (colSpan G.O (g * lb_D (G.P.m + 1) G.P.r (algebraMap G.O G.Kf G.P.w))))
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    ∀ P ∈ tensorLat G.O G.Kf (fun s : Fin (G.P.n' v) =>
        Φ (lamAt (G.P.lam0 v) s) (extO G.O (G.P.ι v) (G.P.σ v) s.val e.src)),
      ((p : G.Kf) ^ G.P.ArV v) • P ∈ tensorLat G.O G.Kf (fun s : Fin (G.P.n' v) =>
        Φ (lamAt (G.P.lam0 v) s) (extO G.O (G.P.ι v) (G.P.σ v) s.val e.tgt)) := by
  obtain ⟨gs, hgs, h1, -, h3⟩ := lb_edgeLat_of_basis G v (restEdgeBasis G v) e he
  have hw := ch_w_ne_zero G v
  set c : G.Kf := algebraMap G.O G.Kf G.P.w with hc
  have hgD : ∀ s, IsUnit (gs s * lb_D (G.P.m + 1) G.P.r c).det := by
    intro s
    rw [Matrix.det_mul]; exact (hgs s).mul (lb_D_det _ _ _ hw)
  have hA : ∏ s : Fin (G.P.n' v), (c ^ (∑ i : Fin (G.P.m + 1) with i.val < G.P.r, lamAt (G.P.lam0 v) s i) *
      c ^ (∑ i : Fin (G.P.m + 1) with i.val < G.P.r, lamAt (G.P.lam0 v) s i)) = (p : G.Kf) ^ G.P.ArV v := by
    rw [Finset.prod_mul_distrib, lb_zpow_sum _ hw, nt_p_eq G v, ← hc]
    unfold Places.ArV Ar
    rw [← zpow_natCast c 2, ← zpow_mul, ← zpow_add₀ hw]
    congr 1
    ring
  intro P hP
  rw [← hA]
  refine lb_tensor G.O G.Kf _ _ _ (fun s F hF => ?_) P hP
  beta_reduce at hF ⊢
  rw [h1] at hF
  rw [h3, mul_smul]
  have hl := kp_lamAt_antitone _ (G.P.dom v) s
  exact hΦ _ hl _ (hgD _) _ (hΦ _ hl _ (hgs _) F hF)
end Formalism.L2.G.Model
