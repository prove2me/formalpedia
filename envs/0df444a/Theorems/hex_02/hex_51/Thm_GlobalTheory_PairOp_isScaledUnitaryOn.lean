-- Prove2me | Theorems.hex_02.hex_51.Thm_GlobalTheory_PairOp_isScaledUnitaryOn
-- name    : GlobalTheory.PairOp.isScaledUnitaryOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T18:41:11.749558+00:00
-- url     : https://prove2.me/theorems/025108ce-773a-4a01-b4d1-e81a247308d9
-- title:
--   Pair Op: is Scaled Unitary On
-- statement:
--   The Pair Op construction uses the is Scaled Unitary On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairOperatorStatement.lean#L597-L608
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairOperatorStatement.lean#L597-L608

import Mathlib
import Definitions.hex_03.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointOperatorIdentities
import Definitions.hex_12.hex_17.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsFFNeZeroThree
import Definitions.hex_df.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.AdjointOperatorIdentities
noncomputable section
open GlobalTheory GlobalTheory.PairOp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : Type}
  {M : Type} [AddCommGroup M] [Module ℂ M]
variable (q : Unif k) (χ : AddChar 𝓀[k] ℂ)
variable {χ}
variable {A B A' B' : Module.End ℂ (Form k n ℂ)}

theorem GlobalTheory.PairOp.isScaledUnitaryOn {W : Submodule ℂ (Form k n ℂ)} {a : ℂ} (ha : a ≠ 0) (ha' : (starRingEnd ℂ) a = a)
    (hA : KeepsFinite A) (hB : KeepsFinite B) (hAW : ∀ φ ∈ W, A φ ∈ W) (hBW : ∀ φ ∈ W, B φ ∈ W) (h : IsAdj A B)
    (hBA : ∀ φ ∈ W, B (A φ) = a • φ) (hAB : ∀ φ ∈ W, A (B φ) = a • φ) : IsScaledUnitaryOn W a A := by sorry
