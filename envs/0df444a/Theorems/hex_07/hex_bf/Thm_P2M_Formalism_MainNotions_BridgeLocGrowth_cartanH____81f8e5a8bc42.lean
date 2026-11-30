-- Prove2me | Theorems.hex_07.hex_bf.Thm_P2M_Formalism_MainNotions_BridgeLocGrowth_cartanH____81f8e5a8bc42
-- name    : P2M_Formalism_MainNotions_BridgeLocGrowth_cartanH____81f8e5a8bc42
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:18:48.222269+00:00
-- url     : https://prove2.me/theorems/07bfc32c-d40a-5fc3-b955-cfc24a3fecfe
-- title:
--   P2 M Formalism Main Notions Bridge Loc Growth cartan H    81f8e5a8bc42: P2 M Formalism Main Notions Bridge Loc Growth cartan H    81f8e5a8bc42
-- statement:
--   The P2 M Formalism Main Notions Bridge Loc Growth cartan H    81f8e5a8bc42 construction uses the P2 M Formalism Main Notions Bridge Loc Growth cartan H    81f8e5a8bc42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLocGrowthA.lean#L155-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLocGrowthA.lean#L155-L166

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLocGrowth
variable {n : ℕ}
variable {m : ℕ} {ε : Fin n → Bool} {ι κ : Fin m → Fin n}

theorem P2M_Formalism_MainNotions_BridgeLocGrowth_cartanH____81f8e5a8bc42 (hι : Function.Injective ι) (hsg : ∀ i j, ε (ι i) ≠ ε (κ j)) (t : Fin m → ℝ) (i : Fin m) :
    cartanH ι κ t (ι i) (κ i) = t i := by sorry

alias «Formalism».«MainNotions».«BridgeLocGrowth».«cartanH_ικ» := P2M_Formalism_MainNotions_BridgeLocGrowth_cartanH____81f8e5a8bc42
