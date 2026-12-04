-- Prove2me | Theorems.hex_1c.hex_19.Thm_GlobalTheory_HeckeLiftsCompare_transport_local
-- name    : GlobalTheory.HeckeLiftsCompare.transport_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:07.69961+00:00
-- url     : https://prove2.me/theorems/1c192073-2d1b-52f1-af8c-537ca5bfb6de
-- title:
--   Hecke Lifts Compare: transport local
-- statement:
--   The Hecke Lifts Compare construction uses the transport local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOpsIffHeckeLiftsAt.lean#L63-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOpsIffHeckeLiftsAt.lean#L63-L91

import Mathlib
import Definitions.hex_33.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalTransferIntertwiners
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalizationParts
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_SplitHeckeAdj_transport_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.HeckeLiftsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeckeLiftsCompare.transport_local {H G : Type} [Group H] [Group G] (φ : H →* G) (N J₀ L₀ : Subgroup H) (J : Subgroup G)
    (q : H → Prop) (χ : J → ℂ) (χ₀ : H → ℂ)
    (hs : ∀ x, ∃ g ∈ N, φ g = x) (hJ : ∀ g, g ∈ N → (φ g ∈ J ↔ g ∈ J₀)) (hJN : ∀ g ∈ J₀, g ∈ N) (hLN : ∀ g ∈ L₀, g ∈ N)
    (hc : ∀ g g', g ∈ L₀ → q g' → Commute g g') (hχe : ∀ g (h : φ g ∈ J), χ ⟨φ g, h⟩ = χ₀ g)
    (hχ : ∀ g ∈ J₀, g ∈ L₀ → χ₀ g = 1)
    (hsp : ∀ k ∈ J₀, ∃ k₁ ∈ J₀, ∃ k₂ ∈ J₀, k₁ ∈ L₀ ∧ q k₂ ∧ k = k₁ * k₂)
    (hR : ∀ α ∈ L₀, ∃ R : Finset H, (∀ γ ∈ R, γ ∈ L₀) ∧ (∀ γ ∈ R, ∃ k₁ ∈ J₀ ⊓ L₀, ∃ k₂ ∈ J₀ ⊓ L₀, γ = k₁ * α * k₂) ∧
      ∀ y, (∃ k₁ ∈ J₀ ⊓ L₀, ∃ k₂ ∈ J₀ ⊓ L₀, y = k₁ * α * k₂) → ∃! γ, γ ∈ R ∧ γ⁻¹ * y ∈ J₀ ⊓ L₀) :
    HkB.LocSplit J (L₀.map φ) ∧ (∀ k : J, (k : G) ∈ L₀.map φ → χ k = 1) ∧
      ∀ x ∈ L₀.map φ, ∃ B : Finset G, (∀ a ∈ B, a ∈ L₀.map φ) ∧ Bridge.IsDC J x B := by sorry
