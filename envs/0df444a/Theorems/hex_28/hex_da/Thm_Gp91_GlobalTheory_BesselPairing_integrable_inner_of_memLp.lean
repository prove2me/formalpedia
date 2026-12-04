-- Prove2me | Theorems.hex_28.hex_da.Thm_Gp91_GlobalTheory_BesselPairing_integrable_inner_of_memLp
-- name    : Gp91.GlobalTheory.BesselPairing.integrable_inner_of_memLp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:37.86025+00:00
-- url     : https://prove2.me/theorems/28daabbf-8b92-5556-b56c-847dc1901869
-- title:
--   Bessel Pairing: integrable inner of mem Lp
-- statement:
--   The Bessel Pairing construction uses the integrable inner of mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorMomentTransfer.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorMomentTransfer.lean#L22-L28

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_35.hex_e6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_29.hex_09.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsometricBesselSideBoundStatement
import Definitions.hex_27.hex_a2.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsometricBesselCompareStatement
import Definitions.hex_af.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorBesselTransferStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_04.hex_0c.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.BesselPairing

theorem Gp91.GlobalTheory.BesselPairing.integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℂ) μ := by sorry
