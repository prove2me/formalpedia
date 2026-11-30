-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_domRing_le_join_51b1e0942fca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:55.701919+00:00
-- url     : https://prove2.me/submissions/fe2e3bd7-3255-458c-a51c-3483eb883add

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
import Theorems.hex_e0.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_self_mem_fracSub_7c309b449b26
import Theorems.hex_15.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_of_forall_fracSub_09382e76e5ce
import Theorems.hex_72.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_locIn_comap_le_fracSub_ba41165de2be
import Theorems.hex_a9.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_chartRingOver_le_join__dce46f8271ae
import Theorems.hex_48.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_chartRingOver_le_join__b7a69943b258
import Theorems.hex_28.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_baseVec_e_f12c64e4926c
import Theorems.hex_43.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pairRing_of_mem_domRing_4714af52f631


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
  {y₁ : (Σ k, ι₁ k) → Ω} {y₀ : (Σ k, ι₀ k) → Ω} {k₀ : K₀} {N N' : ℕ} {e : ι₀ k₀ ≃ Fin (N + 1)}
  {x' : Fin (N' + 1) → Ω}
omit [Fintype K₁] [∀ k, Fintype (ι₁ k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
theorem _root_.solution (hsame : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y₁ (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x'))
    (c₁ : ∀ k, ι₁ k) (c₀ : ∀ k, ι₀ k) (h₁ : ∀ k, y₁ ⟨k, c₁ k⟩ ≠ 0) (h₀ : ∀ k, y₀ ⟨k, c₀ k⟩ ≠ 0) {b : Ω}
    (hb : b ∈ Kleiman.domRing S (baseVec y₀ k₀ e) x' (e (c₀ k₀))) : b ∈ joinRing S y₁ y₀ c₁ c₀ := by
  refine mem_of_forall_fracSub _ b fun P _ => ?_
  have hle₁ := chartRingOver_le_join₁ (S := S) (y₁ := y₁) (y₀ := y₀) c₁ c₀
  have hz : IndefiniteRowSideFullHecke.Kleiman2.locIn _ (P.comap (Subalgebra.inclusion hle₁)) ∈
      IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') := by
    rw [← hsame]
    exact ⟨c₁, h₁, _, inferInstance, rfl⟩
  obtain ⟨c', hc', p', hp', hz'⟩ := hz
  have hT : ∀ u ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c') p',
      u ∈ fracSub (joinRing S y₁ y₀ c₁ c₀) P := by
    intro u hu
    rw [← hz'] at hu
    exact locIn_comap_le_fracSub hle₁ P u hu
  have hi' : x' (c' ()) ≠ 0 := hc' ()
  have hi : baseVec y₀ k₀ e (e (c₀ k₀)) ≠ 0 := by rw [baseVec_e]; exact h₀ k₀
  have hpair : pairRing S x' (baseVec y₀ k₀ e) (c' ()) (e (c₀ k₀)) ≤ fracSub (joinRing S y₁ y₀ c₁ c₀) P := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · have := hp'
      exact hT _ (subset_locIn _ p' (Algebra.subset_adjoin ⟨⟨(), a⟩, rfl⟩))
    · refine self_mem_fracSub _ P ?_
      have : baseVec y₀ k₀ e a / baseVec y₀ k₀ e (e (c₀ k₀)) = y₀ ⟨k₀, e.symm a⟩ / y₀ ⟨k₀, c₀ k₀⟩ := by
        rw [baseVec_e, baseVec_apply]
      show baseVec y₀ k₀ e a / baseVec y₀ k₀ e (e (c₀ k₀)) ∈ _
      rw [this]
      exact chartRingOver_le_join₀ c₁ c₀ (div_mem_chartRingOver c₀ k₀ _)
  exact hpair (mem_pairRing_of_mem_domRing hi' hi hb)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
