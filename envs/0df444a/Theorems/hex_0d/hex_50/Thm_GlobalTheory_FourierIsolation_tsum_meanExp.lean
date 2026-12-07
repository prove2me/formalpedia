-- Prove2me | Theorems.hex_0d.hex_50.Thm_GlobalTheory_FourierIsolation_tsum_meanExp
-- name    : GlobalTheory.FourierIsolation.tsum_meanExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:36:54.759463+00:00
-- url     : https://prove2.me/theorems/0d50322f-3fa2-51a9-816f-8d6cd7ef1822
-- title:
--   Fourier Isolation: tsum mean Exp
-- statement:
--   The Fourier Isolation construction uses the tsum mean Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L71-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L71-L95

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

theorem GlobalTheory.FourierIsolation.tsum_meanExp {ι : Type*} [Countable ι] (a : ι → ℂ) (ha : Summable a) (μ : ι → ℝ) (N : ℕ) :
    (N : ℂ)⁻¹ * ∫ s in (0:ℝ)..N, ∑' i, a i * Complex.exp (-(2 * Real.pi * Complex.I) * ((s * μ i : ℝ) : ℂ))
      = ∑' i, a i * meanExp N (μ i) := by sorry
