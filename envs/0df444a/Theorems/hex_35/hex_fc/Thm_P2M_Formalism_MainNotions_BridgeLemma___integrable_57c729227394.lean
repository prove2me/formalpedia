-- Prove2me | Theorems.hex_35.hex_fc.Thm_P2M_Formalism_MainNotions_BridgeLemma___integrable_57c729227394
-- name    : P2M_Formalism_MainNotions_BridgeLemma___integrable_57c729227394
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:06:35.778554+00:00
-- url     : https://prove2.me/theorems/35fc0f04-bf08-44cd-a7ec-8f5eee74b0ef
-- title:
--   P2 M Formalism Main Notions Bridge Lemma   integrable 57c729227394: P2 M Formalism Main Notions Bridge Lemma   integrable 57c729227394
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma   integrable 57c729227394 construction uses the P2 M Formalism Main Notions Bridge Lemma   integrable 57c729227394 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L929-L933
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L929-L933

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

theorem P2M_Formalism_MainNotions_BridgeLemma___integrable_57c729227394 (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (hph : Integrable (phOf X.I X.σ X.w) (Measure.pi fun v => Formalism.REAL.muG (X.I.ε v))) :
    Integrable X.φ (X.I.muA X.μf) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«φ_integrable» := P2M_Formalism_MainNotions_BridgeLemma___integrable_57c729227394
