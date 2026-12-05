-- Prove2me | Theorems.hex_36.hex_3b.Thm_GlobalTheory_SWQ_FZero_eq_zero_of
-- name    : GlobalTheory.SWQ.FZero.eq_zero_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:22:46.801955+00:00
-- url     : https://prove2.me/theorems/363be0e7-606e-5926-9b31-884968b12cf2
-- title:
--   FZero: eq zero of
-- statement:
--   The FZero construction uses the eq zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L209-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicPeriodicContinuousEqZeroOfFourierCoeff.lean#L209-L360

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FZero
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.FZero.eq_zero_of (ψ : AddChar (AF F) ℂ) (a : Fin N → F) (hψ : IsCharAF F ψ)
    (hann : ∀ x : AF F, (∀ ξ : F, ψ (x * algebraMap F (AF F) ξ) = 1) → ∃ ξ : F, x = algebraMap F (AF F) ξ)
    (ha : ∀ l, a l ≠ 0) (hL : ∀ u, u ∈ Lat F N ↔ ∃ ξ, u = rat ξ)
    {K : Set (Fin N → AF F)} (hK : IsCompact K) (hKc : ∀ u, ∃ ξ, u - rat ξ ∈ K)
    (μ : Measure (Fin N → AF F)) (hμ : μ.IsAddHaarMeasure) (D : Set (Fin N → AF F))
    (hD : IsAddFundamentalDomain (Lat F N) D μ) (hDf : μ D ≠ ∞)
    (P : (Fin N → AF F) → ℂ) (hPc : Continuous P) (hPp : ∀ ξ u, P (rat ξ + u) = P u)
    (hcoef : ∀ ξ : Fin N → F, ∫ u in D, P u * ψ (-(Bd (AF F) a u (rat ξ))) ∂μ = 0) : P = 0 := by sorry
