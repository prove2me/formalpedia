-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.corollary_of_Theorem_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:33.172068+00:00
-- url     : https://prove2.me/submissions/60627c40-457e-45c7-919c-8d16181bc264

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_21.hex_76.Thm_Formalism_MainNotions_WachCoordinates_aprimeConfig_holds
import Theorems.hex_f1.hex_88.Thm_Formalism_MainNotions_WachCoordinates_corAAt_of
import Theorems.hex_c3.hex_6f.Thm_Formalism_MainNotions_LocalTheoryWindows_lenOl_finite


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : D7) (C₁ : ℝ), 0 ≤ C₁ → Conclusion1 D C₁ →
    Formalism.MainNotions.LocalTheoryWindows.H1fGeneratorBoundAll D.loc → JumpsSubL D.loc → Conclusion2 D (max C (4 * C₁)) := by
  obtain ⟨C, hC, hcfg⟩ := aprimeConfig_holds
  refine ⟨C, hC, fun D C₁ hC₁ h1 hgen hsub l _ K LL n _ emb => ?_⟩
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  letI : Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) := Fintype.ofFinite _
  exact corAAt_of _ C hcfg C₁ hC₁ h1.2 n emb _ (h1.1 l K LL n emb) (hsub l K LL n emb)
    (hgen l K LL) (Formalism.MainNotions.LocalTheoryWindows.lenOl_finite (D.loc l) K LL)
end Formalism.MainNotions.WachCoordinates
