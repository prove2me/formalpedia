-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.data_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:13.684979+00:00
-- url     : https://prove2.me/submissions/b3d7f311-4d10-4f18-a11f-40273d2a0bd6

import Definitions.hex_24.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsAdm
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_e0.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsKfin
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_7e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_LayerBound
import Definitions.hex_2f.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_BochIneq
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_00.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_KhwEqZeroSharp
import Definitions.hex_ff.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataClosGenEqTop
import Definitions.hex_42.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidUniversal
import Definitions.hex_de.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidOrth
import Definitions.hex_6a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RorthFunctionalEqZero
import Definitions.hex_f4.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_ClosGenStable
import Definitions.hex_fd.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_MultOne
import Definitions.hex_1e.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsAdm
import Theorems.hex_4c.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_kfin_le
import Theorems.hex_12.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_G2_khw_mem_layer
import Theorems.hex_34.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_kfin_le
import Theorems.hex_60.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isKHWVec_of_isKTypeOf
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_7b.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_khw_mem_layer
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable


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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hgap : StdGap ε lam) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (μ : Fin n → ℝ) :
    FiniteDimensional ℂ
      (sSup {S : Submodule ℂ H | S ≤ closGen E V ∧ Formalism.MainNotions.S.IsKTypeOf ε σ μ S} : Submodule ℂ H) := by
  have hU := isInfUnitary_of_isDerivedOn hσ hD
  have hE := hD.glRep
  obtain ⟨k, hk⟩ := khw_mem_layer hE hU hV hc hgap μ
  have hLf : FiniteDimensional ℂ (layer ε E V k) := finiteDimensional_layer hV.1 k
  have hLK := kStable_of_isKStableSub hσ hD (layer ε E V k) hLf (layer_kStable hE hV.2.1 k)
  have hMf : FiniteDimensional ℂ ((layer ε E V k).map D.subtype) := Module.Finite.map _ _
  have hle : (sSup {S : Submodule ℂ H | S ≤ closGen E V ∧ Formalism.MainNotions.S.IsKTypeOf ε σ μ S} : Submodule ℂ H) ≤
      (layer ε E V k).map D.subtype := by
    refine sSup_le fun S hSmem => ?_
    obtain ⟨hS, hST⟩ := hSmem
    obtain ⟨hSf, hSK, hirr, -, -⟩ := id hST
    have hSM := data_kfin_le hgap hσ hD hV hc hVK S hS hSf (fun g hg x hx => hSK g hg x hx)
    have hSD : S ≤ D := hSM.trans (Submodule.map_subtype_le _ _)
    obtain ⟨w, hwS, hw0, hwμ⟩ := exists_isKHWVec_of_isKTypeOf hσ hD hST hSD
    have hwg : w ∈ genSub E V := by
      obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.1 (hSM hwS)
      have : y = w := Subtype.ext hyw
      exact this ▸ hy
    have hwL := hk w hwg hwμ
    have hS'K : Formalism.MainNotions.S.IsKStableOn ε σ (S ⊓ (layer ε E V k).map D.subtype) := by
      intro g hg v hv
      refine ⟨hSK g hg v hv.1, ?_⟩
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hv.2
      obtain ⟨z, hz, hzeq⟩ := hLK g hg y hy
      exact Submodule.mem_map.2 ⟨z, hz, hzeq⟩
    rcases hirr _ inf_le_left hS'K with h0 | hEq
    · exfalso
      have hmem : (w : H) ∈ S ⊓ (layer ε E V k).map D.subtype :=
        ⟨hwS, Submodule.mem_map_of_mem hwL⟩
      rw [h0, Submodule.mem_bot] at hmem
      exact hw0 (Subtype.ext hmem)
    · rw [← hEq]
      exact inf_le_right
  exact Submodule.finiteDimensional_of_le hle
end ReciprocityTheory.ChartRestriction.DS.G2
