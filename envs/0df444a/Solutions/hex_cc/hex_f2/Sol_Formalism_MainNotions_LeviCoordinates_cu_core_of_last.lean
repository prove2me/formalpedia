-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_core_of_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:12.123673+00:00
-- url     : https://prove2.me/submissions/b715d368-9e16-4916-a5b1-877e9a9e7c8b

import Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
import Definitions.hex_fc.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfFinal
import Theorems.hex_e6.hex_04.Thm_Formalism_MainNotions_LeviCoordinates_cu_haarGrowth_of
import Theorems.hex_5a.hex_05.Thm_Formalism_MainNotions_LeviCoordinates_cu_sizeStep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hn₀ : 1 ≤ n₀) (hX : X.HypB n₀ A) (h : cu.Last X) : cu.Core X := by
  obtain ⟨sU, sL, ⟨S, a1, a2, a3, a4, a5⟩, sK, sA⟩ := h
  exact ⟨sU, cu_haarGrowth_of X hX sL, cu_sizeStep_of X (le_trans hn₀ hX.1.1) S a1 a2 a3 a4 a5, sK, sA⟩
end Formalism.MainNotions.LeviCoordinates
