-- Prove2me | Theorems.hex_01.hex_a6.Thm_GlobalTheory_HermNbr_step_exists
-- name    : GlobalTheory.HermNbr.step_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:44.34362+00:00
-- url     : https://prove2.me/theorems/01a6f499-267d-4088-a446-0061fe70d227
-- title:
--   Herm Nbr: step exists
-- statement:
--   The Herm Nbr construction uses the step exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L11-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L11-L86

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

theorem GlobalTheory.HermNbr.step_exists (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x)) (hc2 : ∀ x, cK (cK x) = x)
    {J : Matrix (Fin r) (Fin r) K} (hJ : J.transpose.map cK = J) {ϖ : O} (hϖ : Irreducible ϖ) [Finite (IsLocalRing.ResidueField O)] {N : ℕ}
    {L Λ : Submodule O (Fin r → K)} (hL : Good cK J ϖ N L) (hΛ : Good cK J ϖ N Λ) (hne : L ≠ Λ)
    (hi : Λ.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    ∃ L' ∈ Nbrs cK J ϖ L, Good cK J ϖ N L' ∧ Λ.toAddSubgroup.relIndex L'.toAddSubgroup ≠ 0 ∧
      Nat.card (IsLocalRing.ResidueField O) * Λ.toAddSubgroup.relIndex L'.toAddSubgroup ≤
        Λ.toAddSubgroup.relIndex L.toAddSubgroup := by sorry
