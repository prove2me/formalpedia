-- Prove2me | Theorems.hex_05.hex_b2.Thm_GlobalTheory_SplitHeckeAdj_transport_local
-- name    : GlobalTheory.SplitHeckeAdj.transport_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:33:18.302277+00:00
-- url     : https://prove2.me/theorems/05b2e633-cbc9-5d2d-bc44-4db9e73137bf
-- title:
--   Split Hecke Adj: transport local
-- statement:
--   The Split Hecke Adj construction uses the transport local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DcOpCommOfCommute.lean#L123-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DcOpCommOfCommute.lean#L123-L173

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_20.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresDoubleCosetAdjointCommuteStatement
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHeckeAdj
variable {D : D7}

theorem GlobalTheory.SplitHeckeAdj.transport_local {H G : Type} [Group H] [Group G] (φ : H →* G) (N J₀ L₀ : Subgroup H) (J : Subgroup G)
    (p q : H → Prop) (K : Set H) (χ : J → ℂ) (χ₀ : H → ℂ)
    (hs : ∀ x, ∃ g ∈ N, φ g = x) (hi : ∀ g g', g ∈ N → g' ∈ N → φ g = φ g' → g = g')
    (hJ : ∀ g, g ∈ N → (φ g ∈ J ↔ g ∈ J₀)) (hJN : ∀ g ∈ J₀, g ∈ N) (hL : ∀ g, g ∈ L₀ ↔ p g) (hpN : ∀ g, p g → g ∈ N)
    (hc : ∀ g g', p g → q g' → Commute g g') (hχe : ∀ g (h : φ g ∈ J), χ ⟨φ g, h⟩ = χ₀ g)
    (hK : ∀ g, p g → (g ∈ J₀ ↔ g ∈ K)) (hχ : ∀ g ∈ J₀, p g → χ₀ g = 1)
    (hsp : ∀ k ∈ J₀, ∃ k₁ ∈ J₀, ∃ k₂ ∈ J₀, p k₁ ∧ q k₂ ∧ k = k₁ * k₂)
    (hθ : ∃ θ : H → H, (∀ g, p g → p (θ g)) ∧ (∀ x y, p x → p y → θ (x * y) = θ y * θ x) ∧ (∀ x, p x → θ (θ x) = x) ∧
      (∀ k ∈ {k | k ∈ K ∧ p k}, θ k ∈ K) ∧
      ∀ g, p g → ∃ a ∈ {k | k ∈ K ∧ p k}, ∃ b ∈ {k | k ∈ K ∧ p k}, θ g = a * g * b) :
    (∀ k ∈ J, ∃ k₁ ∈ J, ∃ k₂ ∈ J, k₁ ∈ L₀.map φ ∧ k = k₁ * k₂ ∧ ∀ l ∈ L₀.map φ, Commute k₂ l) ∧
      (∀ k : J, (k : G) ∈ L₀.map φ → χ k = 1) ∧
      ∃ θ : G → G, (∀ g ∈ L₀.map φ, θ g ∈ L₀.map φ) ∧ (∀ x ∈ L₀.map φ, ∀ y ∈ L₀.map φ, θ (x * y) = θ y * θ x) ∧
        (∀ x ∈ L₀.map φ, θ (θ x) = x) ∧ (∀ k ∈ J ⊓ L₀.map φ, θ k ∈ J) ∧
        ∀ g ∈ L₀.map φ, ∃ a ∈ J ⊓ L₀.map φ, ∃ b ∈ J ⊓ L₀.map φ, θ g = a * g * b := by sorry
