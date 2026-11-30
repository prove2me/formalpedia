-- Prove2me | Theorems.hex_33.hex_2c.Thm_Auto_aux_ergodicJumpEnergy_complexification_le
-- name    : Auto.aux_ergodicJumpEnergy_complexification_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:23.897233+00:00
-- url     : https://prove2.me/theorems/332c091a-96c1-447d-8978-c0b7ae29b1b2
-- title:
--   Auto: aux ergodic Jump Energy complexification le
-- statement:
--   The squared-energy form of the finite real/imaginary expansion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2527-L2561
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2527-L2561

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_ergodicJumpEnergy_complexification_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n J : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : Fin (J + 1) → ℕ) (f : Fin n → X → ℂ)
    (hmem : ∀ ε : Fin n → Fin 2, ∀ j : Fin J,
      MemLp (fun x ↦ aux_realErgodicAverage S (N j.succ) (complexComponent ε f) x -
        aux_realErgodicAverage S (N j.castSucc) (complexComponent ε f) x) 2 μ) :
    aux_ergodicJumpEnergy S N f ≤
      (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
        ∑ ε : Fin n → Fin 2, aux_realErgodicJumpEnergy S N (complexComponent ε f) := by sorry
