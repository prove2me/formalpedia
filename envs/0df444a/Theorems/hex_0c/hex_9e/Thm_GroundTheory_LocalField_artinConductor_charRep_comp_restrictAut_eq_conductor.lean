-- Prove2me | Theorems.hex_0c.hex_9e.Thm_GroundTheory_LocalField_artinConductor_charRep_comp_restrictAut_eq_conductor
-- name    : GroundTheory.LocalField.artinConductor_charRep_comp_restrictAut_eq_conductor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:49.646344+00:00
-- url     : https://prove2.me/theorems/0c9e7e59-5c0b-55a0-8d23-f7c8f2a1d025
-- title:
--   Local Field: artin Conductor char Rep comp restrict Aut eq conductor
-- statement:
--   The Local Field construction uses the artin Conductor char Rep comp restrict Aut eq conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L129-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L129-L153

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.artinConductor_charRep_comp_restrictAut_eq_conductor {L M : IntermediateField K Ω}
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K M] [IsAbelianGalois K M]
    (h : M ≤ L) (ψ : (M ≃ₐ[K] M) →* ℂˣ) (hψ : Function.Injective ψ) :
    artinConductor (charRep (ψ.comp (restrictAut h))) = conductor M := by sorry
