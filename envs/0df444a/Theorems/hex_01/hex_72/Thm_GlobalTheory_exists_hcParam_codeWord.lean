-- Prove2me | Theorems.hex_01.hex_72.Thm_GlobalTheory_exists_hcParam_codeWord
-- name    : GlobalTheory.exists_hcParam_codeWord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:38:50.626196+00:00
-- url     : https://prove2.me/theorems/0172cc78-fa17-5635-8778-fd119ea2b9fa
-- title:
--   Global Theory: exists hc Param code Word
-- statement:
--   The Global Theory construction uses the exists hc Param code Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHcParamCodeWord.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHcParamCodeWord.lean#L66-L69

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_hcParam_codeWord : ∀ (R : Ranks) (G b₀ h : ℕ), 2 ≤ G → R.t + 3 ≤ h → ∃ P : (Fin R.k → Bool) → HCParam R, (∀ c i, (P c).v i = (G : ℚ) * (R.k - 1 - i.1)) ∧ (∀ c j, (P c).b j = b₀ + 2 * h * j.1) ∧ (∀ c j, (P c).e j = b₀ + 2 * h * j.1 + h) ∧ (∀ c (i : Fin R.k), (P c).u i = if i.1 = 0 then (G : ℚ) * (R.k - 1) + 1 / 2 else if i.1 = R.k - 1 then (G : ℚ) - 1 / 2 else if c i then (G : ℚ) * (R.k - i.1) - 1 / 2 else (G : ℚ) * (R.k - 1 - i.1) + 1 / 2) := by sorry
