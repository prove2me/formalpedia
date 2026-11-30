-- Prove2me | Theorems.hex_2c.hex_b6.Thm_GlobalTheory_HermNbr_sub_mem_of_mk_eq
-- name    : GlobalTheory.HermNbr.sub_mem_of_mk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:15:18.616475+00:00
-- url     : https://prove2.me/theorems/2cb61ce5-5028-48f5-b3dd-3f557355c2a5
-- title:
--   Herm Nbr: sub mem of mk eq
-- statement:
--   The Herm Nbr construction uses the sub mem of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L156-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L156-L169

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}

theorem GlobalTheory.HermNbr.sub_mem_of_mk_eq {ϖ : O} (hϖ : Irreducible ϖ) {L : Submodule O (Fin r → K)}
    {v v0 : Fin r → K} (hw : ϖ • v ∈ L) (hw0 : ϖ • v0 ∈ L)
    (h : (QuotientAddGroup.mk (⟨ϖ • v, hw⟩ : L.toAddSubgroup) : L.toAddSubgroup ⧸
      (L.map (ϖ • (LinearMap.id : (Fin r → K) →ₗ[O] (Fin r → K)))).toAddSubgroup.addSubgroupOf
        L.toAddSubgroup) = QuotientAddGroup.mk (⟨ϖ • v0, hw0⟩ : L.toAddSubgroup)) :
    v - v0 ∈ L := by sorry
