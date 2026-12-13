-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_query_length_cap
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T22:17:37.644555+00:00
-- url     : https://prove2.me/submissions/b2fa8332-c64a-4621-a807-b151f17f75d6

import Definitions.hex_fa.hex_c3.Def_DynApproxIdx_Main_NativeBoundedQueryLengthCap

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackFitsBounded (Fits)
open DynApproxIdx.Main.RangeTree.RAM (cap)

private theorem maxBounds (xs : List ℕ) (init b : ℕ) :
    xs.foldl max init ≤ b ↔ init ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih => simp [ih, and_assoc]

theorem solution : NativeBoundedQueryLengthCap.Spec := by
  intro sc w M N k σ i κ P fit scale
  have atQuery : σ[i]? = some (.qry κ P) := fit.index.1
  have inSeq : Op.qry κ P ∈ σ := List.mem_of_getElem? atQuery
  have inWords : P.length ∈ σ.flatMap Op.words := by
    apply List.mem_flatMap.mpr
    refine ⟨Op.qry κ P, inSeq, ?_⟩
    simp [Op.words]
  have lenLe : P.length ≤ maxWord σ := by
    have bound := (maxBounds (σ.flatMap Op.words) 0 (maxWord σ)).1 le_rfl
    exact bound.2 P.length inWords
  have scLe : sc+3 ≤ (sc+3)^8 := Nat.le_self_pow (by norm_num) (sc+3)
  have scLt : sc < cap sc := by
    unfold cap
    omega
  exact lt_of_le_of_lt (lenLe.trans scale) scLt
