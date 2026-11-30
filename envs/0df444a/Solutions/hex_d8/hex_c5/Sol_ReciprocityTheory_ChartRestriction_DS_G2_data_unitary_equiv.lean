-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.data_unitary_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:33:49.948714+00:00
-- url     : https://prove2.me/submissions/24c9693e-d8fa-428e-9bea-195d23486efc

import Definitions.hex_ec.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquiv
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_ff.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataClosGenEqTop
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_7e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_LayerBound
import Definitions.hex_2f.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_BochIneq
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_00.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_KhwEqZeroSharp
import Definitions.hex_42.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidUniversal
import Definitions.hex_de.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidOrth
import Definitions.hex_6a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RorthFunctionalEqZero
import Definitions.hex_f4.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_ClosGenStable
import Definitions.hex_fd.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_MultOne
import Definitions.hex_bd.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsEquiv
import Theorems.hex_f4.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_G2_KTypeIsomorphism_closGen_le_span
import Theorems.hex_a6.hex_98.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_inner_map_map__a3d9c3698dd1
import Theorems.hex_92.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_G2_closGen_stable
import Theorems.hex_a6.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_G2_rigid_universal
import Theorems.hex_8e.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_closGen_le_span
import Theorems.hex_e2.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_exists_phi
import Theorems.hex_a0.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_gns_extend
import Theorems.hex_88.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_gns_intertwine
import Theorems.hex_91.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_inv_mem_UJ
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_mem_closGen
import Theorems.hex_36.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_closGen_stable
import Theorems.hex_4d.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_mul_mem_unitaryJ
import Theorems.hex_93.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_one_mem_unitaryJ
import Theorems.hex_3a.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_rigid_universal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {D₁ : Submodule ℂ H₁}
  {E₁ : Fin n → Fin n → Module.End ℂ D₁} {V₁ : Submodule ℂ D₁}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)} {D₂ : Submodule ℂ H₂}
  {E₂ : Fin n → Fin n → Module.End ℂ D₂} {V₂ : Submodule ℂ D₂}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hgap : StdGap ε lam)
    (hσ₁ : IsURepOn (UJset ε) σ₁) (hD₁ : IsDerivedOn ε σ₁ D₁ E₁) (hV₁ : IsKIrrHW ε E₁ (lowK ε lam) V₁)
    (hc₁ : ∀ v ∈ V₁, casimir E₁ v = (casVal lam : ℂ) • v)
    (hVK₁ : ∀ k ∈ Kset ε, ∀ v ∈ V₁, ∃ w ∈ V₁, (w : H₁) = σ₁ k v) (hV₁0 : V₁ ≠ ⊥)
    (hσ₂ : IsURepOn (UJset ε) σ₂) (hD₂ : IsDerivedOn ε σ₂ D₂ E₂) (hV₂ : IsKIrrHW ε E₂ (lowK ε lam) V₂)
    (hc₂ : ∀ v ∈ V₂, casimir E₂ v = (casVal lam : ℂ) • v)
    (hVK₂ : ∀ k ∈ Kset ε, ∀ v ∈ V₂, ∃ w ∈ V₂, (w : H₂) = σ₂ k v) (hV₂0 : V₂ ≠ ⊥) :
    ∃ U : closGen E₁ V₁ ≃ₗᵢ[ℂ] closGen E₂ V₂, ∀ g ∈ UJset ε, ∀ x y : closGen E₁ V₁,
      (x : H₁) = σ₁ g (y : H₁) → ((U x : closGen E₂ V₂) : H₂) = σ₂ g ((U y : closGen E₂ V₂) : H₂) := by
  obtain ⟨φ, hφK, hφI⟩ := KTypeIsomorphism.exists_phi hσ₁ hD₁ hV₁ hσ₂ hD₂ hV₂
  have huniv := rigid_universal hσ₁ hD₁ hV₁ hc₁ hVK₁ hσ₂ hD₂ hV₂ hc₂ hVK₂ hgap φ hφK hφI
  let y₁ : ↥(UJset ε) × ↥V₁ → H₁ := fun p => σ₁ p.1.1 ((p.2 : D₁) : H₁)
  let y₂ : ↥(UJset ε) × ↥V₁ → H₂ := fun p => σ₂ p.1.1 (((φ p.2 : V₂) : D₂) : H₂)
  have split : ∀ g ∈ UJset ε, ∀ g' ∈ UJset ε, ∃ h ∈ UJset ε,
      σ₁ g' = (σ₁ g).comp (σ₁ h) ∧ σ₂ g' = (σ₂ g).comp (σ₂ h) := by
    intro g hg g' hg'
    obtain ⟨gi, hgi, hggi⟩ := UnitaryGroupOfForm.inv_mem_UJ hg
    have hm : gi * g' ∈ UJset ε := mul_mem_unitaryJ hgi hg'
    have e1 : g * (gi * g') = g' := by rw [← Matrix.mul_assoc, hggi, Matrix.one_mul]
    exact ⟨gi * g', hm, by rw [← hσ₁.1.2 g hg _ hm, e1], by rw [← hσ₂.1.2 g hg _ hm, e1]⟩
  have hI : ∀ i j, inner ℂ (y₂ i) (y₂ j) = inner ℂ (y₁ i) (y₁ j) := by
    rintro ⟨⟨g, hg⟩, v⟩ ⟨⟨g', hg'⟩, v'⟩
    obtain ⟨h, hh, e₁, e₂⟩ := split g hg g' hg'
    show inner ℂ (σ₂ g (((φ v : V₂) : D₂) : H₂)) (σ₂ g' (((φ v' : V₂) : D₂) : H₂)) =
      inner ℂ (σ₁ g ((v : D₁) : H₁)) (σ₁ g' ((v' : D₁) : H₁))
    rw [e₁, e₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      UnitaryGroupOfForm.inner_map_map' hσ₂ hg, UnitaryGroupOfForm.inner_map_map' hσ₁ hg]
    exact huniv h hh v' v
  have h₁ : ∀ i, y₁ i ∈ closGen E₁ V₁ := fun p =>
    closGen_stable hgap hσ₁ hD₁ hV₁ hc₁ hVK₁ p.1.1 p.1.2 _ (UnitaryGroupOfForm.mem_closGen V₁ (p.2 : D₁) p.2.2)
  have h₂ : ∀ i, y₂ i ∈ closGen E₂ V₂ := fun p =>
    closGen_stable hgap hσ₂ hD₂ hV₂ hc₂ hVK₂ p.1.1 p.1.2 _
      (UnitaryGroupOfForm.mem_closGen V₂ ((φ p.2 : V₂) : D₂) (φ p.2).2)
  have hτ₁ : ∀ g (hg : g ∈ UJset ε) (p : ↥(UJset ε) × ↥V₁),
      σ₁ g (y₁ p) = y₁ (⟨g * p.1.1, mul_mem_unitaryJ hg p.1.2⟩, p.2) := by
    intro g hg p
    show σ₁ g (σ₁ p.1.1 _) = σ₁ (g * p.1.1) _
    rw [hσ₁.1.2 g hg _ p.1.2]
    rfl
  have hτ₂ : ∀ g (hg : g ∈ UJset ε) (p : ↥(UJset ε) × ↥V₁),
      σ₂ g (y₂ p) = y₂ (⟨g * p.1.1, mul_mem_unitaryJ hg p.1.2⟩, p.2) := by
    intro g hg p
    show σ₂ g (σ₂ p.1.1 _) = σ₂ (g * p.1.1) _
    rw [hσ₂.1.2 g hg _ p.1.2]
    rfl
  obtain ⟨v₀, hv₀V, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₁0
  have hne₁ : ∃ i, y₁ i ≠ 0 := by
    refine ⟨(⟨1, one_mem_unitaryJ ε⟩, ⟨v₀, hv₀V⟩), ?_⟩
    show σ₁ 1 ((v₀ : D₁) : H₁) ≠ 0
    rw [hσ₁.1.1]
    intro h
    have h' : ((v₀ : D₁) : H₁) = 0 := h
    exact hv₀ (Subtype.ext h')
  have hne₂ : ∃ i, y₂ i ≠ 0 := by
    refine ⟨(⟨1, one_mem_unitaryJ ε⟩, ⟨v₀, hv₀V⟩), ?_⟩
    show σ₂ 1 (((φ ⟨v₀, hv₀V⟩ : V₂) : D₂) : H₂) ≠ 0
    rw [hσ₂.1.1]
    intro h
    have h' : (((φ ⟨v₀, hv₀V⟩ : V₂) : D₂) : H₂) = 0 := h
    have hh := hφI ⟨v₀, hv₀V⟩ ⟨v₀, hv₀V⟩
    rw [h', inner_zero_left] at hh
    exact hv₀ (Subtype.ext (inner_self_eq_zero.1 hh.symm))
  have hd₁ := KTypeIsomorphism.closGen_le_span hgap hσ₁ hD₁ hV₁ hc₁ hVK₁ y₁ h₁
    (fun g hg i => ⟨_, hτ₁ g hg i⟩) hne₁
  have hd₂ := KTypeIsomorphism.closGen_le_span hgap hσ₂ hD₂ hV₂ hc₂ hVK₂ y₂ h₂
    (fun g hg i => ⟨_, hτ₂ g hg i⟩) hne₂
  obtain ⟨U, hU⟩ := KTypeIsomorphism.gns_extend y₁ y₂ hI (closGen E₁ V₁) (closGen E₂ V₂)
    (Submodule.isClosed_topologicalClosure _) (Submodule.isClosed_topologicalClosure _) h₁ h₂ hd₁ hd₂
  refine ⟨U, fun g hg x y hxy => ?_⟩
  exact KTypeIsomorphism.gns_intertwine y₁ y₂ _ _ h₁ hd₁ U hU (σ₁ g) (σ₂ g)
    (fun p => (⟨g * p.1.1, mul_mem_unitaryJ hg p.1.2⟩, p.2)) (hτ₁ g hg) (hτ₂ g hg)
    (closGen_stable hgap hσ₁ hD₁ hV₁ hc₁ hVK₁ g hg) x y hxy
end ReciprocityTheory.ChartRestriction.DS.G2
