-- Prove2me | Theorems.hex_42.hex_85.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_tendsto_tprod_compl_one_73c966d3ffd5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_tendsto_tprod_compl_one_73c966d3ffd5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:43:28.740572+00:00
-- url     : https://prove2.me/theorems/4285c70a-7a26-547f-83fb-f1ec6600c119
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Tail Product tendsto tprod compl one 73c966d3ffd5: P2 M Global Theory Companion Theory Hypotheses  One V Tail Product tendsto tprod compl one 73c9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Tail Product tendsto tprod compl one 73c966d3ffd5 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Tail Product tendsto tprod compl one 73c966d3ffd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EulerFactorStandardMeasureIdentity.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/EulerFactorStandardMeasureIdentity.lean#L55-L69

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_a1.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.TailProduct

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_tendsto_tprod_compl_one_73c966d3ffd5 {ι : Type} (f : ι → ℝ)
    (hs : Summable (fun v => |f v - 1|)) :
    Filter.Tendsto (fun S : Finset ι => ∏' v : {v // v ∉ S}, f v) Filter.atTop (nhds 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«TailProduct».«tendsto_tprod_compl_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_TailProduct_tendsto_tprod_compl_one_73c966d3ffd5
