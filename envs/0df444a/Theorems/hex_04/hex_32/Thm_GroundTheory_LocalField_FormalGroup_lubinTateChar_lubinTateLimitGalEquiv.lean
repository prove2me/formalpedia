-- Prove2me | Theorems.hex_04.hex_32.Thm_GroundTheory_LocalField_FormalGroup_lubinTateChar_lubinTateLimitGalEquiv
-- name    : GroundTheory.LocalField.FormalGroup.lubinTateChar_lubinTateLimitGalEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:12:25.366331+00:00
-- url     : https://prove2.me/theorems/0432f9ab-b6eb-56ac-976f-ed870473e0ec
-- title:
--   Formal Group: lubin Tate Char lubin Tate Limit Gal Equiv
-- statement:
--   The Formal Group construction uses the lubin Tate Char lubin Tate Limit Gal Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateLimitGalois.lean#L307-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateLimitGalois.lean#L307-L310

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

theorem GroundTheory.LocalField.FormalGroup.lubinTateChar_lubinTateLimitGalEquiv (hf : IsLubinTateSeries π f) (u : 𝒪[K]ˣ) (n : ℕ) :
    lubinTateChar hπ hf n (lubinTateField_le_lubinTateLimit hπ hf n)
      (lubinTateLimitGalEquiv (Ω := Ω) hπ hf u) = unitsMk π n u := by sorry
