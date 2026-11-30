-- Prove2me | solution 1 for P2M_LateralTheory_E_ProjectiveLineCharts__LineOpens_of_223290b14395
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:47:41.284755+00:00
-- url     : https://prove2.me/submissions/b3e435f2-809a-44c4-9ec0-fa6a95396eb7

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
import Theorems.hex_b3.hex_84.Thm_P2M_LateralTheory_E_ProjectiveLineCharts__rA_comp_756d24fd14c7
import Theorems.hex_1a.hex_7c.Thm_P2M_LateralTheory_E_ProjectiveLineCharts__transport_3f8f72ce1281
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.ProjectiveLineCharts₂
namespace LateralTheory.E.ProjectiveLineCharts₂
theorem _root_.solution (hP : ProjectiveLineTwoAffineChartsPolynomialGenerated) (hB : ChartBC) : LineOpens := by
  intro A _ _ Z p hIL hZ
  obtain ⟨L, u, l, hu, ⟨_, f, hf⟩, rfl⟩ := hIL
  obtain ⟨U0, V0, x, y, hU0, hV0, h1, h2, h3, h4, hsx, hsy⟩ := hP
  obtain ⟨hU1, hsU⟩ := hB A l f hf U0 x hU0 hsx
  obtain ⟨hV1, hsV⟩ := hB A l f hf V0 y hV0 hsy
  obtain ⟨k1, k2, k3, k4⟩ := transport f x y h1 h2 h3 h4
  obtain ⟨m1, m2, m3, m4⟩ := transport u _ _ k1 k2 k3 k4
  have hUa : IsAffineOpen (u ⁻¹ᵁ (f ⁻¹ᵁ U0)) := hU1.preimage u
  have hVa : IsAffineOpen (u ⁻¹ᵁ (f ⁻¹ᵁ V0)) := hV1.preimage u
  have hint : ∀ (W : L.Opens) (z : Γ(L, W)), IsAffineOpen W →
      Function.Surjective (Polynomial.eval₂RingHom (rA l W) z) →
      (Polynomial.eval₂RingHom (rA (u ≫ l) (u ⁻¹ᵁ W)) (u.app W z)).IsIntegral := by
    intro W z hW hs
    have he : Polynomial.eval₂RingHom (rA (u ≫ l) (u ⁻¹ᵁ W)) (u.app W z) =
        (u.app W).hom.comp (Polynomial.eval₂RingHom (rA l W) z) := by
      apply Polynomial.ringHom_ext
      · intro a; simp [rA_comp]
      · simp
    rw [he]
    exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ hs) (u.isIntegral_app W hW)
  by_cases hne : ((u ⁻¹ᵁ (f ⁻¹ᵁ U0) ⊓ u ⁻¹ᵁ (f ⁻¹ᵁ V0) : Z.Opens) : Set Z).Nonempty
  · exact Or.inr ⟨_, _, _, _, hUa, hVa, m1, m2, m3, hne, m4, hint _ _ hU1 hsU, hint _ _ hV1 hsV⟩
  · left
    have : IsIntegral Z := hZ.1
    have hUV : ¬ (((u ⁻¹ᵁ (f ⁻¹ᵁ U0) : Z.Opens) : Set Z).Nonempty ∧
        ((u ⁻¹ᵁ (f ⁻¹ᵁ V0) : Z.Opens) : Set Z).Nonempty) := by
      rintro ⟨a, b⟩
      exact hne (nonempty_preirreducible_inter (u ⁻¹ᵁ (f ⁻¹ᵁ U0)).isOpen (u ⁻¹ᵁ (f ⁻¹ᵁ V0)).isOpen a b)
    rcases not_and_or.mp hUV with h | h
    · have : u ⁻¹ᵁ (f ⁻¹ᵁ V0) = ⊤ := by
        rw [eq_top_iff]; intro z _
        have hz : z ∈ u ⁻¹ᵁ (f ⁻¹ᵁ U0) ⊔ u ⁻¹ᵁ (f ⁻¹ᵁ V0) := m1 ▸ trivial
        rcases (TopologicalSpace.Opens.mem_sup.mp hz) with hz | hz
        · exact absurd ⟨z, hz⟩ h
        · exact hz
      exact this ▸ hVa
    · have : u ⁻¹ᵁ (f ⁻¹ᵁ U0) = ⊤ := by
        rw [eq_top_iff]; intro z _
        have hz : z ∈ u ⁻¹ᵁ (f ⁻¹ᵁ U0) ⊔ u ⁻¹ᵁ (f ⁻¹ᵁ V0) := m1 ▸ trivial
        rcases (TopologicalSpace.Opens.mem_sup.mp hz) with hz | hz
        · exact hz
        · exact absurd ⟨z, hz⟩ h
      exact this ▸ hUa
end LateralTheory.E.ProjectiveLineCharts₂
