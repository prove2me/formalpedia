-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.tabCol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:05:31.271567+00:00
-- url     : https://prove2.me/submissions/6615bb53-3d57-4bc5-80ee-a4e486d553d2

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange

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
theorem _root_.solution {n : ℕ} (I : ℤ → Finset (Fin n)) (c : ℤ) : tabCol I c = Formalism.InvariantFactorPaths.GelfandTsetlinBases.hatIdx I c := by
  unfold tabCol Formalism.InvariantFactorPaths.GelfandTsetlinBases.hatIdx
  split_ifs
  · rfl
  · exact (Finset.compl_eq_univ_sdiff _).symm
end Formalism.MainNotions.G.ColumnFamilies
