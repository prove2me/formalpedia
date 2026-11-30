-- Prove2me | Theorems.hex_0a.hex_1e.Thm_GlobalTheory_CompanionTheory_AdelicFlow_coord_theta
-- name    : GlobalTheory.CompanionTheory.AdelicFlow.coord_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:50:13.741149+00:00
-- url     : https://prove2.me/theorems/0a1ebc99-e1ff-5839-8001-0374d73462ff
-- title:
--   Adelic Flow: coord theta
-- statement:
--   The Adelic Flow construction uses the coord theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarScalingByRealIdele.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarScalingByRealIdele.lean#L87-L93

import Mathlib
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_95.hex_e4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarScalingByRealIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicFlow
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AdelicFlow.coord_theta [IsTotallyReal F] (θ : ℝ →+* InfiniteAdeleRing F) (t : ℝ)
    (w : InfinitePlace F) :
    InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal w) (θ t w) = t := by sorry
