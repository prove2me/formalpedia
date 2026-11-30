-- Prove2me | Theorems.hex_0f.hex_16.Thm_GlobalTheory_SupLaw_Model_all_laws
-- name    : GlobalTheory.SupLaw.Model.all_laws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:15:36.912961+00:00
-- url     : https://prove2.me/theorems/0f163fd9-76b8-513b-951a-aebfd0fa26d9
-- title:
--   Model: all laws
-- statement:
--   The Model construction uses the all laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L267-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L267-L273

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.SupLaw GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)
variable (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)

theorem GlobalTheory.SupLaw.Model.all_laws : ∃ (D' : D7) (E : XD D') (e : D'.ntw.Tw ≃ D.ntw.Tw), (∀ i, D'.ntw.NonzeroIndexPlace i ↔ D.ntw.NonzeroIndexPlace (e i)) ∧
    (∀ i, ∀ j ∈ Finset.Icc 1 D'.R.m, ∀ b, Nontrivial (D'.nexp.Fm i j b) ∧ E.Dat0 i j b = Set.univ ∧
      Function.Surjective (D'.nexp.th i j b)) ∧
    SupG D' ∧ SupFull D' ∧ SupHk D' ∧ UnivSup D' E ∧ HkComm D' ∧ OffRange D' ∧ HkSS D' := by sorry
