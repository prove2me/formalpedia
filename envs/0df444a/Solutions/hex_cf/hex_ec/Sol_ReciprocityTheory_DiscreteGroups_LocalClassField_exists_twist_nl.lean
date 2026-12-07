-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_twist_nl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:47.578041+00:00
-- url     : https://prove2.me/submissions/5c0a3463-93e7-4c16-91b8-41d1099f46dd

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Theorems.hex_1d.hex_cb.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_of_mem_commutator
import Theorems.hex_2f.hex_af.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_range_resGK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
open scoped commutatorElement
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {M : IntermediateField ℚ_[p] (PadicAlgCl p)} (hKM : K ≤ M) [(subG p K M).Normal]
    [(subG p K L).Normal] (σ : GK p K)
    (hσ : ∀ g : GalLK p K M, g ∈ Subgroup.zpowers (QuotientGroup.mk σ : GalLK p K M))
    (hcomm : commutator (GK p M) ≤ subG p M L) (g : GK p K) (hg : g ∈ subG p K L ⊔ commutator (GK p K)) :
    ∃ h' : GK p M, g⁻¹ * (σ * resGK hKM h' * σ⁻¹ * (resGK hKM h')⁻¹) ∈ subG p K L := by
  let π : GK p K →* GalLK p K L := QuotientGroup.mk' (subG p K L)
  have hπ : Surjective π := QuotientGroup.mk'_surjective _
  let H : Subgroup (GalLK p K L) := (subG p K M).map π
  have : H.Normal := Subgroup.Normal.map inferInstance π hπ
  have hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, ← range_resGK hKM] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    have h1 : ⁅a, b⁆ ∈ subG p M L :=
      hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have h2 : ⁅resGK hKM a, resGK hKM b⁆ ∈ subG p K L := by
      rw [← map_commutatorElement]; exact h1
    have h3 : π ⁅resGK hKM a, resGK hKM b⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h2
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h3
    exact h3
  have hs : ∀ x : GalLK p K L, ∃ k : ℤ, x * (π σ) ^ k ∈ H := by
    intro x
    obtain ⟨x, rfl⟩ := hπ x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hσ (QuotientGroup.mk x))
    refine ⟨-k, x * σ ^ (-k), ?_, by rw [map_mul, map_zpow]⟩
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ← hk, zpow_neg,
      mul_inv_cancel]
  have hx : π g ∈ commutator (GalLK p K L) := by
    have h1 : π g ∈ (subG p K L ⊔ commutator (GK p K)).map π := Subgroup.mem_map_of_mem _ hg
    have e : (subG p K L).map π = ⊥ := (Subgroup.map_eq_bot_iff _).2 (QuotientGroup.ker_mk' _).ge
    rwa [Subgroup.map_sup, e, bot_sup_eq, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 hπ, ← commutator_def] at h1
  obtain ⟨_, ⟨h0, hh0, rfl⟩, hx'⟩ := exists_of_mem_commutator H hH (π σ) hs (π g) hx
  rw [SetLike.mem_coe, ← range_resGK hKM] at hh0
  obtain ⟨h', rfl⟩ := hh0
  refine ⟨h', ?_⟩
  rw [← QuotientGroup.eq]
  exact hx'
end ReciprocityTheory.DiscreteGroups.LocalClassField
