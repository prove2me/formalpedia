-- Prove2me | Theorems.hex_25.hex_28.Thm_GlobalTheory_ThK_CtInt_exists_domain_integrableOn
-- name    : GlobalTheory.ThK.CtInt.exists_domain_integrableOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:35:20.341099+00:00
-- url     : https://prove2.me/theorems/25288f65-b755-5b9e-9d9d-542538a115d1
-- title:
--   Ct Int: exists domain integrable On
-- statement:
--   The Ct Int construction uses the exists domain integrable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentHaarFundamentalDomainExists.lean#L32-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentHaarFundamentalDomainExists.lean#L32-L59

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_9b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaIntegralContinuousStatement
import Definitions.hex_94.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCompactFundamentalSetStatement
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExists
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CtInt
attribute [local instance] GlobalTheory.ThK.CtInt.topRingAE'

theorem GlobalTheory.ThK.CtInt.exists_domain_integrableOn : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ →
    ∃ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure ∧
      IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ ∧ μ 𝓕 = 1 ∧
      (∀ Φ ∈ PolData B G.M, ∀ h, IntegrableOn (fun u : unip σ G.W H' => G.M.I om Φ (u.1 * h)) 𝓕 μ) ∧
      ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ h, IntegrableOn (fun u : unip σ G.W H' => G.M'.I om' Φ' (u.1 * h)) 𝓕 μ := by sorry
