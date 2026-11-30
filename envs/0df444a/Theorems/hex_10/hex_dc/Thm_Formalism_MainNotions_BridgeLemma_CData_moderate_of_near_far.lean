-- Prove2me | Theorems.hex_10.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_CData_moderate_of_near_far
-- name    : Formalism.MainNotions.BridgeLemma.CData.moderate_of_near_far
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:12.476199+00:00
-- url     : https://prove2.me/theorems/10dc99c3-8552-55af-8c65-60f31da35857
-- title:
--   CData: moderate of near far
-- statement:
--   The CData construction uses the moderate of near far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L444-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L444-L490

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)

theorem Formalism.MainNotions.BridgeLemma.CData.moderate_of_near_far {εN c₁ A₂ δ : ℝ} {Mod : Set X.I.GA} (hM : MeasurableSet Mod) (hV : X.FinVol)
    (hp : X.I.IsPosType X.e) (hA₂ : 0 ≤ A₂) (h0δ : 0 ≤ δ)
    (hδ : δ ≤ Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))))
    (hN : X.NearStep εN c₁ A₂ Mod) (hF : X.FarPoint εN δ Mod) : X.ModerateSum c₁ (A₂ + 1) Mod := by sorry
