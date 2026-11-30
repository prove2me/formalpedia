-- Prove2me | Theorems.hex_39.hex_e5.Thm_GlobalTheory_HermNbr_isStep_unit_smul
-- name    : GlobalTheory.HermNbr.isStep_unit_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:15:10.679714+00:00
-- url     : https://prove2.me/theorems/39e5f204-a07c-4813-8478-aaca90571039
-- title:
--   Herm Nbr: is Step unit smul
-- statement:
--   The Herm Nbr construction uses the is Step unit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L131-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitMulMemIff.lean#L131-L142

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

theorem GlobalTheory.HermNbr.isStep_unit_smul (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x))
    {J : Matrix (Fin r) (Fin r) K} {ϖ : O} {L : Submodule O (Fin r → K)} {v : Fin r → K}
    (hs : IsStep cK J ϖ L v) {b : O} (hb : IsUnit b) : IsStep cK J ϖ L (b • v) := by sorry
