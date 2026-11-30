-- Prove2me | Theorems.hex_01.hex_b5.Thm_LateralTheory_E_LeafSpreadRelDimPf_Spread_exists_ne_zero_of_constructible
-- name    : LateralTheory.E.LeafSpreadRelDimPf.Spread.exists_ne_zero_of_constructible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:58.529349+00:00
-- url     : https://prove2.me/theorems/01b5bc28-3a28-5302-b7f6-93d7b3c55ea9
-- title:
--   Spread: exists ne zero of constructible
-- statement:
--   The Spread construction uses the exists ne zero of constructible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L76-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L76-L107

import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a9.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadRelDimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split LateralTheory.E.LeafSpreadSmoothPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadRelDimPf LateralTheory.E.LeafSpreadRelDimPf.Spread
open Topology TopologicalSpace

theorem LateralTheory.E.LeafSpreadRelDimPf.Spread.exists_ne_zero_of_constructible {A : Type} [CommRing A] [IsDomain A] (T : Set (PrimeSpectrum A))
    (hT : IsConstructible T) (h : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∉ T) :
    ∃ f : A, f ≠ 0 ∧ ∀ p ∈ T, f ∈ p.asIdeal := by sorry
