-- Prove2me | Theorems.hex_19.hex_57.Thm_GlobalTheory_HermNbr_mem_perp
-- name    : GlobalTheory.HermNbr.mem_perp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:56:03.809709+00:00
-- url     : https://prove2.me/theorems/1957dc78-c92b-4691-9414-7aa3e1e40452
-- title:
--   Herm Nbr: mem perp
-- statement:
--   The Herm Nbr construction uses the mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HfAlgSmulRight.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HfAlgSmulRight.lean#L104-L108

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight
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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
open scoped BigOperators
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}

theorem GlobalTheory.HermNbr.mem_perp {cK : K ≃+* K} {J : Matrix (Fin r) (Fin r) K}
    {L : Submodule O (Fin r → K)}
    {v x : Fin r → K} : x ∈ _root_.GlobalTheory.HermNbr.perp cK J L v ↔
      x ∈ L ∧ _root_.GlobalTheory.HermNbr.hf cK J v x ∈ (algebraMap O K).range := by sorry
