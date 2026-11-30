-- Prove2me | Theorems.hex_34.hex_f5.Thm_GlobalTheory_ChowHt_Associativity_map_colon_singleton
-- name    : GlobalTheory.ChowHt.Associativity.map_colon_singleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:27.961816+00:00
-- url     : https://prove2.me/theorems/34f5daf4-b47e-4700-b5f0-db88bb69e129
-- title:
--   Associativity: map colon singleton
-- statement:
--   The Associativity construction uses the map colon singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L62-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L62-L95

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {A : Type} [CommRing A]

theorem GlobalTheory.ChowHt.Associativity.map_colon_singleton {B : Type} [CommRing B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (I : Ideal A) (f : A) :
    (Submodule.colon I {f}).map (algebraMap A B) =
      Submodule.colon (I.map (algebraMap A B)) {algebraMap A B f} := by sorry
