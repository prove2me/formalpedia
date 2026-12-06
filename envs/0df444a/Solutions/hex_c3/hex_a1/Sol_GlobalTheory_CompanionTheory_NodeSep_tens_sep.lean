-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NodeSep.tens_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:35:31.16627+00:00
-- url     : https://prove2.me/submissions/9b63d392-c83a-4f75-9488-0a747b4c483e

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Theorems.hex_96.hex_22.Thm_GlobalTheory_CompanionTheory_NodeSep_tens_smooth
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NodeSep
variable {A Y X : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X] [Module ℂ X]
variable {G₁ G₂ A₁ A₂ X₁ X₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [AddCommGroup A₁] [Module ℂ A₁] [AddCommGroup A₂] [Module ℂ A₂] [AddCommGroup X₁] [Module ℂ X₁]
  [AddCommGroup X₂] [Module ℂ X₂]
namespace GlobalTheory.CompanionTheory.NodeSep
theorem _root_.solution (σ₁ : Representation ℂ G₁ A₁) (σ₂ : Representation ℂ G₂ A₂) {J₁ J₂ : Type}
    (L₁ : J₁ → A₁ →ₗ[ℂ] X₁) (L₂ : J₂ → A₂ →ₗ[ℂ] X₂)
    (h₁ : ∀ a, SmVec σ₁ a → (∀ j, L₁ j a = 0) → a = 0) (h₂ : ∀ a, SmVec σ₂ a → (∀ j, L₂ j a = 0) → a = 0)
    {x : A₁ ⊗[ℂ] A₂} (hx : SmVec (GlobalTheory.SmGL.extTensor σ₁ σ₂) x)
    (h0 : ∀ j₁ j₂, TensorProduct.map (L₁ j₁) (L₂ j₂) x = 0) : x = 0 := by
  obtain ⟨K₁, K₂, m₁, m₂, z, rfl⟩ := tens_smooth σ₁ σ₂ hx
  have bf : (⨅ j, LinearMap.ker (L₁ j ∘ₗ K₁.subtype)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
    have := h₁ a.1 (m₁ a.1 a.2) fun j => (Submodule.mem_iInf _).1 ha j
    exact Subtype.ext this
  have bg : (⨅ j, LinearMap.ker (L₂ j ∘ₗ K₂.subtype)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
    have := h₂ a.1 (m₂ a.1 a.2) fun j => (Submodule.mem_iInf _).1 ha j
    exact Subtype.ext this
  rw [tens_joint _ _ bf bg z fun j₁ j₂ => by
    have := h0 j₁ j₂
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp] at this
    exact this, map_zero]
end GlobalTheory.CompanionTheory.NodeSep
