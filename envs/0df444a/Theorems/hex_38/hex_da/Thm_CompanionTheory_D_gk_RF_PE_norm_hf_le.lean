-- Prove2me | Theorems.hex_38.hex_da.Thm_CompanionTheory_D_gk_RF_PE_norm_hf_le
-- name    : CompanionTheory.D.gk.RF.PE.norm_hf_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:21:48.898935+00:00
-- url     : https://prove2.me/theorems/38dab205-1784-4281-83fc-48f002d91478
-- title:
--   PE: norm hf le
-- statement:
--   The PE construction uses the norm hf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L115-L122

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.PE.norm_hf_le {n : ℕ} (ε : Fin n → Bool) {a b : Fin n → ℂ} {s : ℝ} (ha : ∀ i, ‖a i‖ ≤ s) (hb : ∀ i, ‖b i‖ ≤ s) :
    ‖hf (Formalism.REAL.Jm ε) a b‖ ≤ n * (s * s) := by sorry
