-- Prove2me | Theorems.hex_00.hex_8f.Thm_GlobalTheory_CompanionTheory_NodeSep_tens_equiv
-- name    : GlobalTheory.CompanionTheory.NodeSep.tens_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:28.173498+00:00
-- url     : https://prove2.me/theorems/008f4fff-9003-5ebd-847b-6800fb68ed8d
-- title:
--   Node Sep: tens equiv
-- statement:
--   The Node Sep construction uses the tens equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRangeOfKer.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRangeOfKer.lean#L139-L149

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem GlobalTheory.CompanionTheory.NodeSep.tens_equiv (σ₁ : Representation ℂ G₁ A₁) (σ₂ : Representation ℂ G₂ A₂) (τ₁ : Representation ℂ G₁ X₁)
    (τ₂ : Representation ℂ G₂ X₂) (L₁ : A₁ →ₗ[ℂ] X₁) (L₂ : A₂ →ₗ[ℂ] X₂)
    (h₁ : ∀ g a, SmVec σ₁ a → L₁ (σ₁ g a) = τ₁ g (L₁ a)) (h₂ : ∀ g a, SmVec σ₂ a → L₂ (σ₂ g a) = τ₂ g (L₂ a))
    {x : A₁ ⊗[ℂ] A₂} (hx : SmVec (GlobalTheory.SmGL.extTensor σ₁ σ₂) x) (g : G₁ × G₂) :
    TensorProduct.map L₁ L₂ (GlobalTheory.SmGL.extTensor σ₁ σ₂ g x) = GlobalTheory.SmGL.extTensor τ₁ τ₂ g (TensorProduct.map L₁ L₂ x) := by sorry
