-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.LocFinF_of_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:06.094206+00:00
-- url     : https://prove2.me/submissions/17668210-1d10-4a05-a062-e59663296918

import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Theorems.hex_e4.hex_2f.Thm_Formalism_MainNotions_LeviCoordinates_rr_locFin_of_integrable
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h1 : X.e 1 ≠ 0) : LocFinF X := by
  have hH : X.μf.IsHaarMeasure := hX.2.1.2.2.2.1
  have hadm := hX.1.2.2.2.2.2.2.1
  exact rr_locFin_of_integrable X.μf X.e hadm.1 hX.2.1.2.2.2.2.2.2.1 h1
end Formalism.MainNotions.LeviCoordinates
