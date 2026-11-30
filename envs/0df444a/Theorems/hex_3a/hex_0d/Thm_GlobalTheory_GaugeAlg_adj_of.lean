-- Prove2me | Theorems.hex_3a.hex_0d.Thm_GlobalTheory_GaugeAlg_adj_of
-- name    : GlobalTheory.GaugeAlg.adj_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:18:21.487343+00:00
-- url     : https://prove2.me/theorems/3a0dc9ab-c171-4b6f-8574-14e6d659c6d4
-- title:
--   Gauge Alg: adj of
-- statement:
--   The Gauge Alg construction uses the adj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L304-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L304-L336

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeAlg
open Matrix Formalism.UG
variable {E : Type} [Field E] [CharZero E] {s : E →+* E}
omit [CharZero E]

theorem GlobalTheory.GaugeAlg.adj_of (hs : ∀ x, s (s x) = x) {n : ℕ} {a a' : E} {J₁ J₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    (h₁ : HN s (blk a J₁)) {R : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) E} (hR : R.det ≠ 0)
    (h : cT s R * blk a J₁ * R = blk a' J₂)
    (hv : hform s J₁ (fun i => R i.succ 0) (fun i => R i.succ 0) ≠ 0) : Adj s a J₁ a' J₂ := by sorry
