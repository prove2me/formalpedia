-- Prove2me | Theorems.hex_10.hex_95.Thm_P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58
-- name    : P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:02.268134+00:00
-- url     : https://prove2.me/theorems/10952a80-dcd2-5e8f-a200-bdc3d3906bf5
-- title:
--   P2 M Global Theory T exists cochain ev eq of natural  79c43b75bf58: P2 M Global Theory T exists cochain ev eq of natural  79c43b75bf58
-- statement:
--   The P2 M Global Theory T exists cochain ev eq of natural  79c43b75bf58 construction uses the P2 M Global Theory T exists cochain ev eq of natural  79c43b75bf58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCochainEvEqOfNaturalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCochainEvEqOfNaturalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_08.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNatural
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58 : ∀ (R : Type) [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (a : ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + n = s → ∀ U : Scheme.{0}, Sx E p U → Sec (I.X s) U), (∀ p s h (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U), Sec.res g (a p s h U x) = a p s h V (x.res g)) → ∃ α : Cochain ((chains R).obj E) I n, ∀ p s h U x, ev α p s h U x = a p s h U x := by sorry

alias «GlobalTheory».«T».«exists_cochain_ev_eq_of_natural'» := P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58
