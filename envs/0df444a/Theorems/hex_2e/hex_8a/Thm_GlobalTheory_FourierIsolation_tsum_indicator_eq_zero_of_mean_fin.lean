-- Prove2me | Theorems.hex_2e.hex_8a.Thm_GlobalTheory_FourierIsolation_tsum_indicator_eq_zero_of_mean_fin
-- name    : GlobalTheory.FourierIsolation.tsum_indicator_eq_zero_of_mean_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:36:19.187071+00:00
-- url     : https://prove2.me/theorems/2e8a8fe4-060b-54dd-98ec-0348d4c6e180
-- title:
--   Fourier Isolation: tsum indicator eq zero of mean fin
-- statement:
--   The Fourier Isolation construction uses the tsum indicator eq zero of mean fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L123-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L123-L173

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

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
noncomputable section
open GlobalTheory GlobalTheory.FourierIsolation

theorem GlobalTheory.FourierIsolation.tsum_indicator_eq_zero_of_mean_fin {ι : Type*} [Countable ι] : ∀ (K : ℕ) (a : ι → ℂ), Summable a →
    ∀ (μ : ι → Fin K → ℝ),
    (∀ s : Fin K → ℝ, ∑' i, a i * Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ k, s k * μ i k : ℝ) : ℂ)) = 0) →
    ∑' i, Set.indicator {i | μ i = 0} a i = 0 := by sorry
