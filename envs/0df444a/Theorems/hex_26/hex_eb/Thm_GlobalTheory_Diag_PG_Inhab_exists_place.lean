-- Prove2me | Theorems.hex_26.hex_eb.Thm_GlobalTheory_Diag_PG_Inhab_exists_place
-- name    : GlobalTheory.Diag.PG.Inhab.exists_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:17:42.201773+00:00
-- url     : https://prove2.me/theorems/26eb6af3-a638-5fee-8430-02234257673a
-- title:
--   Inhab: exists place
-- statement:
--   The Inhab construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L273-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L273-L349

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField

theorem GlobalTheory.Diag.PG.Inhab.exists_place (R : Ranks) (Del h : ℕ) (x a b b' S M : ℝ) (hD : 1 ≤ Del) (hh : R.t + 3 ≤ 2 * h) (hx : 1 ≤ x)
    (hS : S * S = b) (hM : 10 ≤ M) (hMS : M * M ≤ S) (hSb : S ≤ b' / x) (hba' : b' ≤ a) (hba : b ≤ a) (haM : a ≤ M * b)
    (hkD : 4 * (R.k : ℝ) * Del ≤ M) (heta : 2 * (R.m : ℝ) * h ≤ M) (p : Prop) :
    ∃ P : HCParam R, (∀ i, P.v i = ((R.k - 2 - i.1 : ℕ) : ℚ) * (4 * Del)) ∧
      (∀ (l : ℕ) (hl : l < R.k - 2), P.u ⟨l + 1, by omega⟩ = P.v ⟨l, by omega⟩ - 1 / 2) ∧
      (∀ (j : ℕ) (hj : j + 1 < R.m), P.b ⟨j + 1, hj⟩ - P.b ⟨j, by omega⟩ = 2 * h) ∧
      (∀ j, S ≤ (P.b j : ℝ) ∧ (P.b j : ℝ) ≤ b ^ 2) ∧
      (∀ h0 h1, (P.b ⟨R.m - 1, h1⟩ : ℝ) ≤ 2 * (P.b ⟨0, h0⟩ : ℝ)) ∧
      (p → ∀ k0 k1 m0, ((P.u ⟨0, k0⟩ : ℝ) = (⌈a⌉ : ℝ) + ((R.k : ℝ) - 1) / 2 ∧
          (P.u ⟨R.k - 1, k1⟩ : ℝ) = -(⌈b'⌉ : ℝ) - ((R.k : ℝ) - 1) / 2 ∧
          (P.b ⟨0, m0⟩ : ℝ) = (⌈b'⌉ : ℝ) + (⌊b' / x⌋ : ℝ) ∧
          ∀ j, (P.e j : ℝ) ≤ (⌈b'⌉ : ℝ) + b' / x + 2 * (R.m : ℝ) * h) ∧
        S ≤ (P.u ⟨0, k0⟩ : ℝ) ∧ (P.u ⟨0, k0⟩ : ℝ) ≤ b ^ 2 ∧ 3 ≤ (P.b ⟨0, m0⟩ : ℝ) + (P.u ⟨R.k - 1, k1⟩ : ℝ) ∧
          (P.b ⟨0, m0⟩ : ℝ) / 2 ≤ -(P.u ⟨R.k - 1, k1⟩ : ℝ)) ∧
      (¬ p → (∀ k0, P.u ⟨0, k0⟩ = ((R.k - 2 : ℕ) : ℚ) * (4 * Del) + 4 * R.k * Del + 1 / 2) ∧
        (∀ k1, P.u ⟨R.k - 1, k1⟩ = -1 / 2) ∧ ∀ j, b ≤ (P.b j : ℝ) ∧ (P.e j : ℝ) ≤ b + 2 * (R.m : ℝ) * h + 1) := by sorry
