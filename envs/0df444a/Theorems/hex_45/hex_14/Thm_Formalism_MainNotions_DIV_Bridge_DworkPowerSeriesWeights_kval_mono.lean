-- Prove2me | Theorems.hex_45.hex_14.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_kval_mono
-- name    : Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.kval_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:38.094362+00:00
-- url     : https://prove2.me/theorems/45147a20-d617-5d2d-a11d-1abb50332f9d
-- title:
--   Dwork Power Series Weights: kval mono
-- statement:
--   The Dwork Power Series Weights construction uses the kval mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L264-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L264-L272

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds

theorem Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.kval_mono {N0 N1 l : ℕ} [Fact l.Prime] {Lt : Type} [Fintype Lt] [DecidableEq Lt] {nu : Lt → YoungDiagram}
    {Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]} {B B' : ℝ} (h : product_zeroth_first_parts.KvalGe N0 N1 l nu Th B) (hB : B' ≤ B) :
    product_zeroth_first_parts.KvalGe N0 N1 l nu Th B' := by sorry
