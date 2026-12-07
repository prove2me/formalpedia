-- Prove2me | Theorems.hex_01.hex_29.Thm_GlobalTheory_OrbitVanish_integral_eq_zero
-- name    : GlobalTheory.OrbitVanish.integral_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:46:17.87273+00:00
-- url     : https://prove2.me/theorems/0129c48d-a522-501e-af04-e0cbd5e8d1d1
-- title:
--   Orbit Vanish: integral eq zero
-- statement:
--   The Orbit Vanish construction uses the integral eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledLeftInvariantContinuous.lean#L42-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledLeftInvariantContinuous.lean#L42-L134

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_b7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapHaarEqOfLattice
import Definitions.hex_49.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarInvEqOfLattice
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
import Definitions.hex_74.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitNonsingularStatement
import Definitions.hex_fb.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitIntegralStatement
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitUnipotentStatement
import Definitions.hex_97.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDetEqOneStatement
import Definitions.hex_cb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentSubgroupClosedStatement
import Definitions.hex_74.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainStatement
import Definitions.hex_e9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingContinuousRationalStatement
import Definitions.hex_2c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledLeftInvariantContinuous
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
set_option maxHeartbeats 1600000
open GlobalTheory.OrbitVanish

theorem GlobalTheory.OrbitVanish.integral_eq_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d r s : ℕ) (W : Spc F E d), W.IsSkew σ B r s → IsCMExt F E σ →
    ∀ W₂ : Spc F E (d + d), W₂.J = dblGram finSumFinEquiv W.J →
    ∀ i : UA σ W.J × UA σ W.J →* UA σ W₂.J, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
    ∀ Φ : UA σ W₂.J → ℂ, Continuous Φ →
    GlobalTheory.AutomorphicL2Unitary.LeftInv ((siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) ⊓ ratU σ W₂.J) Φ →
    (∀ p : siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype,
      aOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype p = 1 → ∀ g, Φ (p * g) = Φ g) →
    ∀ w : UA σ W.J → ℂ, Continuous w → (∀ x y, w (x * y) = w x * w y) → (∀ γ ∈ ratU σ W.J, w γ = 1) →
    (∀ x : UA σ W.J, Matrix.GeneralLinearGroup.det x.1 = 1 → w x = 1) →
    ∀ μ : Measure (UA σ W.J), μ.IsHaarMeasure →
    ∀ f : UA σ W.J → ℂ, Continuous f → (∀ γ ∈ ratU σ W.J, ∀ h, f (γ * h) = f h) → GlobalTheory.ThKLiftCusp.IsCuspW W f →
    ∀ γ ∈ ratU σ W₂.J, (¬ ∃ δ ∈ ratU σ W.J, γ * (i (1, δ))⁻¹ ∈ siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) →
    ∀ S : Subgroup (UA σ W.J),
      (∀ g, g ∈ S ↔ g ∈ ratU σ W.J ∧ γ * i (1, g) * γ⁻¹ ∈ siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) →
    ∀ (h : UA σ W.J) (D : Set (UA σ W.J)), IsFundamentalDomain S D μ →
      IntegrableOn (fun x => f x * (Φ (γ * i (h, x)) * w x)) D μ →
      ∫ x in D, f x * (Φ (γ * i (h, x)) * w x) ∂μ = 0 := by sorry
