-- Prove2me | Theorems.hex_1c.hex_72.Thm_GlobalTheory_LowTypeRestriction_exists_bump
-- name    : GlobalTheory.LowTypeRestriction.exists_bump
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:28:25.509874+00:00
-- url     : https://prove2.me/theorems/1c729817-53ec-503c-8595-80561c22cfcc
-- title:
--   Low Type Restriction: exists bump
-- statement:
--   The Low Type Restriction construction uses the exists bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothVecLowKSub.lean#L66-L80

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.LowTypeRestriction.exists_bump {n : ℕ} {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : U ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ φ : Matrix (Fin n) (Fin n) ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, φ x ≠ 0 → x ∈ U) ∧
      (∀ x, 0 ≤ φ x) ∧ φ 1 = 1 ∧ ∀ k ∈ unitaryGroup (Fin n) ℂ, ∀ x, φ (kᴴ * x * k) = φ x := by sorry
