-- Prove2me | Theorems.hex_28.hex_9c.Thm_GlobalTheory_ConeTateDecay_value_decay
-- name    : GlobalTheory.ConeTateDecay.value_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:07.585531+00:00
-- url     : https://prove2.me/theorems/289ccdc7-852f-5bcf-9a73-52c16c1cee56
-- title:
--   Cone Tate Decay: value decay
-- statement:
--   The Cone Tate Decay construction uses the value decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedFold.lean#L27-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleMatchedFold.lean#L27-L67

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_af.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedCompare
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFold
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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeTateDecay
open GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConeTateDecay.value_decay {κ κ₁ ι : Type} [Fintype κ] [Fintype κ₁] [Fintype ι] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    (S U : ι → (κ → AF F) × (κ → AF F)) (hSU : ∀ i j, (S j).1 ⬝ᵥ (U i).2 - (U i).1 ⬝ᵥ (S j).2 = if i = j then 1 else 0)
    (e : ((κ → AF F) → ℂ) →ₗ[ℂ] (κ₁ → mixedEmbedding.mixedSpace F) → ℂ)
    (hsl : ∀ g ∈ SB (κ → Af F), ∃ L : SInf F κ →L[ℂ] SInf F κ₁, ∀ f, ⇑(L f) = e (pureA F f g))
    (hinv : ∀ i (a : AF F), ∀ Φ ∈ schA F κ, e (schr ψ (a • U i) Φ) = e Φ)
    {Ω : Set (ι → Af F)} (hΩ : IsCompact Ω) (y : κ₁ → mixedEmbedding.mixedSpace F) (N : ℕ) :
    ∀ Φ ∈ schA F κ, ∃ C : ℝ, ∀ x : ι → AF F, (fun i => (x i).2) ∈ Ω →
      ‖e (schr ψ (∑ i, x i • S i) Φ) y‖ * (1 + ‖fun i => evI F (x i)‖) ^ N ≤ C := by sorry
