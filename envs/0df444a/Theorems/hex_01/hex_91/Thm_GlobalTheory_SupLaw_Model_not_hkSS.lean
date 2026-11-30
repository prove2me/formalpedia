-- Prove2me | Theorems.hex_01.hex_91.Thm_GlobalTheory_SupLaw_Model_not_hkSS
-- name    : GlobalTheory.SupLaw.Model.not_hkSS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:58.53858+00:00
-- url     : https://prove2.me/theorems/0191b422-46d1-5efc-b3d2-cb2cf290c2f6
-- title:
--   Model: not hk SS
-- statement:
--   The Model construction uses the not hk SS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L345-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean#L345-L367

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

theorem GlobalTheory.SupLaw.Model.not_hkSS [Nontrivial (G0g D.nd)] (i : D.ntw.Tw) (hi : D.ntw.NonzeroIndexPlace i) (k P) (hP : HkIdx (D := D) i k P)
    (he : D.nexp.eAlg i true ≠ 0) : ∃ A, ¬ HkSS (rec D A s) := by sorry
