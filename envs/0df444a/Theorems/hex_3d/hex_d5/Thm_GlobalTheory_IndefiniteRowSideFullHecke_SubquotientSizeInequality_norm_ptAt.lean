-- Prove2me | Theorems.hex_3d.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SubquotientSizeInequality_norm_ptAt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality.norm_ptAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:55:57.069408+00:00
-- url     : https://prove2.me/theorems/3dd5f43a-7a72-4c53-9b4a-168576e82e77
-- title:
--   Subquotient Size Inequality: norm pt At
-- statement:
--   The Subquotient Size Inequality construction uses the norm pt At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/SubquotientSizeInequality.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/SubquotientSizeInequality.lean#L31-L33

import Mathlib
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type*} [Field K] [NumberField K] [StarRing K]
  {V ι : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
omit [StarRing K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [NumberField K]

theorem GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality.norm_ptAt (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)
    (y : V) : ‖ptAt b X v y‖ = normAt b X v y := by sorry
