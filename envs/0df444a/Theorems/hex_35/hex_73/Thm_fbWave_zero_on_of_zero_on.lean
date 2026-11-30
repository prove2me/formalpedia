-- Prove2me | Theorems.hex_35.hex_73.Thm_fbWave_zero_on_of_zero_on
-- name    : fbWave_zero_on_of_zero_on
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:26.66412+00:00
-- url     : https://prove2.me/theorems/357324a3-ddbc-5e59-b3bc-f535eb3a5137
-- title:
--   fb Wave zero on of zero on: fb Wave zero on of zero on
-- statement:
--   The fb Wave zero on of zero on construction uses the fb Wave zero on of zero on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2032-L2046
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2032-L2046

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fbWave_zero_on_of_zero_on {k : ℝ} (hk : k ≠ 0) {V : Set ℂ} (hV : IsOpen V) :
    ∀ (N : ℕ) (m : ℤ), m.natAbs = N → (∀ z ∈ V, fbWave k m z = 0) →
      ∀ z ∈ V, fbWave k 0 z = 0 := by sorry
