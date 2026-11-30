-- Prove2me | Theorems.hex_2f.hex_0b.Thm_GlobalTheory_associated_of_associated_at_height_one
-- name    : GlobalTheory.associated_of_associated_at_height_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:13:21.927492+00:00
-- url     : https://prove2.me/theorems/2f0b4e90-c45a-5a70-a5b2-b7c3f64e7e18
-- title:
--   Global Theory: associated of associated at height one
-- statement:
--   The Global Theory construction uses the associated of associated at height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AssociatedOfHeightOneLocalizations.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AssociatedOfHeightOneLocalizations.lean#L37-L47

import Mathlib
import Definitions.hex_ff.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_MemRangeOfForallHeightOne
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedOfHeightOneLocalizations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.associated_of_associated_at_height_one :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] (a b : A),
      a ≠ 0 → b ≠ 0 →
      (∀ (q : Ideal A) [q.IsPrime], q.height = 1 →
        Associated (algebraMap A (Localization.AtPrime q) a)
          (algebraMap A (Localization.AtPrime q) b)) →
      Associated a b := by sorry
