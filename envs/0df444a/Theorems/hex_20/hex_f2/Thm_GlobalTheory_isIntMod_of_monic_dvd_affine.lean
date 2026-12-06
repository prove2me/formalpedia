-- Prove2me | Theorems.hex_20.hex_f2.Thm_GlobalTheory_isIntMod_of_monic_dvd_affine
-- name    : GlobalTheory.isIntMod_of_monic_dvd_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T17:51:22.414683+00:00
-- url     : https://prove2.me/theorems/20f25383-7a9f-525f-97c1-fc48c70f6b06
-- title:
--   Global Theory: is Int Mod of monic dvd affine
-- statement:
--   The Global Theory construction uses the is Int Mod of monic dvd affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleOfCharPoly.lean#L7-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleOfCharPoly.lean#L7-L78

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMemStatement
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleOfCharPoly
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin

theorem GlobalTheory.isIntMod_of_monic_dvd_affine : ∀ (A : Type) [Ring A] [Algebra ℂ A] (Z : Subalgebra ℂ A) (I : Submodule ℂ A) (H : A),
    (∀ i ∈ I, H * i ∈ I) → ∀ (N : ℕ) (c q : ℕ → A), c N = 1 → (∀ k ≤ N, c k ∈ Z) →
    (∀ u : ℂ, ∑ k ∈ Finset.range (N + 1), u ^ k • c k - (u • (1 : A) + H) * ∑ k ∈ Finset.range N, u ^ k • q k ∈ I) →
    IsIntMod Z I H := by sorry
