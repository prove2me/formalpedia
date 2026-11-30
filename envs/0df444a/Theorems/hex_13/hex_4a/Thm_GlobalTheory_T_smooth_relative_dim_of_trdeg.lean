-- Prove2me | Theorems.hex_13.hex_4a.Thm_GlobalTheory_T_smooth_relative_dim_of_trdeg
-- name    : GlobalTheory.T.smooth_relative_dim_of_trdeg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:38:51.955991+00:00
-- url     : https://prove2.me/theorems/134aac8f-45e3-5b75-bc9a-db9ce8893f71
-- title:
--   T: smooth relative dim of trdeg
-- statement:
--   The T construction uses the smooth relative dim of trdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothRelativeDimOfTrdegStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothRelativeDimOfTrdegStatement.lean#L6-L10

import Mathlib
import Definitions.hex_a3.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRelativeDimOfTrdeg
import Mathlib
import Definitions.hex_f4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRelativeDimOfTrdegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_relative_dim_of_trdeg : ∀ {X S : Scheme.{0}} (f : X ⟶ S) (n : ℕ), Smooth f →
    (∀ x : X, (∀ x' : X, f x' = f x → x' ⤳ x → x' = x) →
      @Algebra.trdeg (S.residueField (f x)) (X.residueField x) _ _ (f.residueFieldMap x).hom.toAlgebra = n) →
    SmoothOfRelativeDimension n f := by sorry
