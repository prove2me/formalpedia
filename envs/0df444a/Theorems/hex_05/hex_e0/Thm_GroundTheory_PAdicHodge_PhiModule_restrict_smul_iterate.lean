-- Prove2me | Theorems.hex_05.hex_e0.Thm_GroundTheory_PAdicHodge_PhiModule_restrict_smul_iterate
-- name    : GroundTheory.PAdicHodge.PhiModule.restrict_smul_iterate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:46.694501+00:00
-- url     : https://prove2.me/theorems/05e0724e-db0f-58c6-99d6-84960211037c
-- title:
--   Phi Module: restrict smul iterate
-- statement:
--   The Phi Module construction uses the restrict smul iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L90-L95

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {R : Type*} [CommRing R] {φ : R →+* R}

theorem GroundTheory.PAdicHodge.PhiModule.restrict_smul_iterate [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {Φ : M →ₛₗ[φ] M} {N : Submodule R M}
    [Module.Free R N] [Module.Finite R N] (h : IsStable Φ N) (d : ℕ) (c : R) :
    restrict (c • iterate Φ d) N ((h.iterate d).smul c) = c • iterate (restrict Φ N h) d := by sorry
