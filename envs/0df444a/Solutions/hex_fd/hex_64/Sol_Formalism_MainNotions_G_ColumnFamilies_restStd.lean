-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:41:36.902147+00:00
-- url     : https://prove2.me/submissions/2838a5bc-da98-493d-b48e-058b7ff463ba

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Theorems.hex_e8.hex_8e.Thm_Formalism_MainNotions_G_ColumnFamilies_tabCol_eq
import Theorems.hex_fe.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_dom_iff_le
import Theorems.hex_6a.hex_1f.Thm_Formalism_MainNotions_G_ColumnFamilies_index_off_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestStd := by
  intro n N mu I
  unfold IsSt Formalism.InvariantFactorPaths.GelfandTsetlinBases.IsStd
  constructor
  · rintro ⟨_, h2, h3⟩
    refine ⟨h2, fun c => ?_⟩
    rw [Formalism.InvariantFactorPaths.GelfandTsetlinBases.Branch.dom_iff, dom_iff_le]
    intro t
    rw [← tabCol_eq, ← tabCol_eq]
    exact h3 c t
  · rintro ⟨h2, h3⟩
    refine ⟨index_off_range mu I h2, h2, fun c t => ?_⟩
    have := (dom_iff_le _ _).1 ((Formalism.InvariantFactorPaths.GelfandTsetlinBases.Branch.dom_iff _ _).1 (h3 c)) t
    rw [← tabCol_eq, ← tabCol_eq] at this
    exact this
end Formalism.MainNotions.G.ColumnFamilies
