-- Prove2me | Theorems.hex_1c.hex_0b.Thm_GlobalTheory_AlmostEt_Inhab_isDerOn_derivation
-- name    : GlobalTheory.AlmostEt.Inhab.isDerOn_derivation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:08.598054+00:00
-- url     : https://prove2.me/theorems/1c0b43fb-cc14-4d8f-b4d4-be839bbfd774
-- title:
--   Inhab: is Der On derivation
-- statement:
--   The Inhab construction uses the is Der On derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L69-L71

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]

theorem GlobalTheory.AlmostEt.Inhab.isDerOn_derivation [Module A M] (D : Derivation A S M) (B : Subalgebra A S) :
    IsDerOn B (D : S → M) := by sorry
