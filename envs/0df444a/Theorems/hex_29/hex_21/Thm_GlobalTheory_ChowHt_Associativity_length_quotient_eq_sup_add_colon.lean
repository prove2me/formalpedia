-- Prove2me | Theorems.hex_29.hex_21.Thm_GlobalTheory_ChowHt_Associativity_length_quotient_eq_sup_add_colon
-- name    : GlobalTheory.ChowHt.Associativity.length_quotient_eq_sup_add_colon
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:18.327866+00:00
-- url     : https://prove2.me/theorems/2921efad-932d-4781-9046-15aa2aae1989
-- title:
--   Associativity: length quotient eq sup add colon
-- statement:
--   The Associativity construction uses the length quotient eq sup add colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L16-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L16-L60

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

theorem GlobalTheory.ChowHt.Associativity.length_quotient_eq_sup_add_colon (K : Ideal A) (f : A) :
    Module.length A (A ⧸ K) =
      Module.length A (A ⧸ Submodule.colon K {f}) +
        Module.length A (A ⧸ (K ⊔ Ideal.span {f})) := by sorry
