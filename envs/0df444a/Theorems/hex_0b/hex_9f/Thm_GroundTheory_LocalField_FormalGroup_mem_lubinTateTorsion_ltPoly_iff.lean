-- Prove2me | Theorems.hex_0b.hex_9f.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion_ltPoly_iff
-- name    : GroundTheory.LocalField.FormalGroup.mem_lubinTateTorsion_ltPoly_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:01.942756+00:00
-- url     : https://prove2.me/theorems/0b9fbe12-2f4b-5dfd-92a6-e8b9f84348ac
-- title:
--   Formal Group: mem lubin Tate Torsion lt Poly iff
-- statement:
--   The Formal Group construction uses the mem lubin Tate Torsion lt Poly iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L349-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L349-L354

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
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
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π}

theorem GroundTheory.LocalField.FormalGroup.mem_lubinTateTorsion_ltPoly_iff (n : ℕ)
    (x : IdealPoint Ω (lubinTateFormalGroup hπ (isLubinTateSeries_ltPoly π))) :
    x ∈ lubinTateTorsion Ω (isLubinTateSeries_ltPoly π) n ↔
      aeval x.val ((ltPolyIter π n).map (algebraMap 𝒪[K] K)) = 0 := by sorry
