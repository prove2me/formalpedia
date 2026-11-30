-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.cast_sup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:34.835596+00:00
-- url     : https://prove2.me/submissions/82315305-656c-4d03-8ad2-697baaa7a30f

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x ∈ s, (f x : ℝ) ≤ B) : ((s.sup f : ℕ) : ℝ) ≤ B := by
  have h1 : s.sup f ≤ ⌊B⌋₊ := Finset.sup_le fun x hx => Nat.le_floor (h x hx)
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le hB)
end Formalism.MainNotions.WachCoordinates
