-- Prove2me | Theorems.hex_21.hex_bd.Thm_GlobalTheory_HSAmp_EllCount_volume_eq_lintegral
-- name    : GlobalTheory.HSAmp.EllCount.volume_eq_lintegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:09:41.689663+00:00
-- url     : https://prove2.me/theorems/21bd1cae-e1fd-543a-b3c2-a4a84d79691e
-- title:
--   Ell Count: volume eq lintegral
-- statement:
--   The Ell Count construction uses the volume eq lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqLintegral.lean#L77-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqLintegral.lean#L77-L112

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_05.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.EllCount
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.HSAmp.EllCount.volume_eq_lintegral (E : Set (ι → ℝ)) (hE : MeasurableSet E) :
    volume E = ∫⁻ x in Set.pi Set.univ (fun _ : ι => Set.Ico (0 : ℝ) 1),
      (({z : ι → ℤ | x + (fun i => (z i : ℝ)) ∈ E}.encard : ℕ∞) : ENNReal) := by sorry
