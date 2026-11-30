-- Prove2me | Theorems.hex_09.hex_cf.Thm_P2M_GroundTheory_LocalField_FormalGroup_lubinTateLimitGalEquiv_apply__c28b36e9811f
-- name    : P2M_GroundTheory_LocalField_FormalGroup_lubinTateLimitGalEquiv_apply__c28b36e9811f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:11:56.504401+00:00
-- url     : https://prove2.me/theorems/09cfc6b3-4499-5451-b2d2-fe5e7e893ad1
-- title:
--   P2 M Ground Theory Local Field Formal Group lubin Tate Limit Gal Equiv apply  c28b36e9811f: P2 M Ground Theory Local Field Formal Group lubin Tate Limit Gal Equiv apply  c28b36e9811f
-- statement:
--   The P2 M Ground Theory Local Field Formal Group lubin Tate Limit Gal Equiv apply  c28b36e9811f construction uses the P2 M Ground Theory Local Field Formal Group lubin Tate Limit Gal Equiv apply  c28b36e9811f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateLimitGalois.lean#L304-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateLimitGalois.lean#L304-L305

import Mathlib
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField Topology Filter
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
variable [IsSepClosed Ω]

theorem P2M_GroundTheory_LocalField_FormalGroup_lubinTateLimitGalEquiv_apply__c28b36e9811f (hf : IsLubinTateSeries π f) (u : 𝒪[K]ˣ) :
    lubinTateLimitGalEquiv (Ω := Ω) hπ hf u = lubinTateLimitAut hπ hf u := by sorry

alias «GroundTheory».«LocalField».«FormalGroup».«lubinTateLimitGalEquiv_apply'» := P2M_GroundTheory_LocalField_FormalGroup_lubinTateLimitGalEquiv_apply__c28b36e9811f
