-- Prove2me | Theorems.hex_0a.hex_1f.Thm_P2M_GlobalTheory_CochainLim___pb_ce8abf96eac9
-- name    : P2M_GlobalTheory_CochainLim___pb_ce8abf96eac9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:24:56.044833+00:00
-- url     : https://prove2.me/theorems/0a1f9070-2794-5b56-b4af-034e951b161a
-- title:
--   P2 M Global Theory Cochain Lim   pb ce8abf96eac9: P2 M Global Theory Cochain Lim   pb ce8abf96eac9
-- statement:
--   The P2 M Global Theory Cochain Lim   pb ce8abf96eac9 construction uses the P2 M Global Theory Cochain Lim   pb ce8abf96eac9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContCxOfDegreewise.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContCxOfDegreewise.lean#L33-L34

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_da.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContCxOfDegreewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CochainLim
universe v u w w'
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem P2M_GlobalTheory_CochainLim___pb_ce8abf96eac9 {A B L : CochainComplex C ℤ} {n : ℤ} (f : A ⟶ B) (z : Cochain B L n) (m : ℤ) :
    δ n m (pb f z) = pb f (δ n m z) := by sorry

alias «GlobalTheory».«CochainLim».«δ_pb» := P2M_GlobalTheory_CochainLim___pb_ce8abf96eac9
