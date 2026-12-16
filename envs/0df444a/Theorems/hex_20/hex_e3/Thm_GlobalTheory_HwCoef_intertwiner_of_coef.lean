-- Prove2me | Theorems.hex_20.hex_e3.Thm_GlobalTheory_HwCoef_intertwiner_of_coef
-- name    : GlobalTheory.HwCoef.intertwiner_of_coef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:48:49.377094+00:00
-- url     : https://prove2.me/theorems/20e33f79-db0a-5dbd-b081-ea765adf4b1e
-- title:
--   Hw Coef: intertwiner of coef
-- statement:
--   The Hw Coef construction uses the intertwiner of coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerOfCoef.lean#L88-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerOfCoef.lean#L88-L183

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftCompatible
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleEquivStatement
import Definitions.hex_33.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLiftMaximalCompact
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_bb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompaStatement
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.HwCoef

theorem GlobalTheory.HwCoef.intertwiner_of_coef {Γ : Type} [Monoid Γ] {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (ρ₁ : Γ → V₁ →ₗ[ℂ] V₁) (ρ₂ : Γ → V₂ →ₗ[ℂ] V₂)
    (L₁ : Submodule ℂ V₁) (L₂ : Submodule ℂ V₂)
    (hmul₁ : ∀ g h v, ρ₁ (g * h) v = ρ₁ g (ρ₁ h v)) (hone₁ : ∀ v, ρ₁ 1 v = v)
    (hmul₂ : ∀ g h v, ρ₂ (g * h) v = ρ₂ g (ρ₂ h v)) (hone₂ : ∀ v, ρ₂ 1 v = v)
    (hst₁ : ∀ g, ∀ v ∈ L₁, ρ₁ g v ∈ L₁) (hst₂ : ∀ g, ∀ v ∈ L₂, ρ₂ g v ∈ L₂)
    (hirr₁ : ∀ N : Submodule ℂ V₁, N ≤ L₁ → (∀ g, ∀ v ∈ N, ρ₁ g v ∈ N) → N = ⊥ ∨ N = L₁)
    (hirr₂ : ∀ N : Submodule ℂ V₂, N ≤ L₂ → (∀ g, ∀ v ∈ N, ρ₂ g v ∈ N) → N = ⊥ ∨ N = L₂)
    {x : V₁} (hx : x ∈ L₁) (ξ : V₁ →ₗ[ℂ] ℂ) {y : V₂} (hy : y ∈ L₂) (η : V₂ →ₗ[ℂ] ℂ) (hηy : η y = 1)
    (hco : ∀ g, ξ (ρ₁ g x) = η (ρ₂ g y)) :
    ∃ s : V₁ →ₗ[ℂ] V₂, L₁.map s ≤ L₂ ∧ s x = y ∧ ∀ g, ∀ v ∈ L₁, s (ρ₁ g v) = ρ₂ g (s v) := by sorry
