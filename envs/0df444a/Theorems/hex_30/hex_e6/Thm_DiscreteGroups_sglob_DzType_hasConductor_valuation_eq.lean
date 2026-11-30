-- Prove2me | Theorems.hex_30.hex_e6.Thm_DiscreteGroups_sglob_DzType_hasConductor_valuation_eq
-- name    : DiscreteGroups.sglob.DzType.hasConductor_valuation_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:39:01.759421+00:00
-- url     : https://prove2.me/theorems/30e6cb41-e702-5872-97bb-07e21a7314b1
-- title:
--   Dz Type: has Conductor valuation eq
-- statement:
--   The Dz Type construction uses the has Conductor valuation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsUniformizerValuation.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsUniformizerValuation.lean#L106-L108

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem DiscreteGroups.sglob.DzType.hasConductor_valuation_eq {ψ : AddChar k Circle} {c c' : kˣ} (h : HasConductor ψ c)
    (h' : HasConductor ψ c') : valuation k (c : k) = valuation k (c' : k) := by sorry
