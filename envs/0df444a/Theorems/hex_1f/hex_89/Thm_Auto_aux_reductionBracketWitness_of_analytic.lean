-- Prove2me | Theorems.hex_1f.hex_89.Thm_Auto_aux_reductionBracketWitness_of_analytic
-- name    : Auto.aux_reductionBracketWitness_of_analytic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:08.734137+00:00
-- url     : https://prove2.me/theorems/1f89f32a-2964-456c-82d2-e7c18e132bb7
-- title:
--   Auto: aux reduction Bracket Witness of analytic
-- statement:
--   Reassemble a pointwise analytic bound indexed by all labeled slots into
--   the finite witness required by bracket domination.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4939-L4969
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4939-L4969

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionBracketWitness_of_analytic {n : ℕ} (D : ReductionData)
    (h : ℕ)
    (hmajorant : ∀ j : ℤ, ∀ v : RealPlane,
      |reductionNKernel n D h j v| ≤
        C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
          ∑ q ∈ D.triples, ∑ slot : Fin 8,
            aux_reductionBracketTerm D h (q, slot) j v) :
    Nonempty (aux_ReductionBracketDominationWitness (n := n) D h) := by sorry
