-- Prove2me | Theorems.hex_11.hex_9d.Thm_GroundTheory_PAdicHodge_PhiModule_degIn_eq
-- name    : GroundTheory.PAdicHodge.PhiModule.degIn_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:59.874751+00:00
-- url     : https://prove2.me/theorems/119dc3dc-f8a9-4226-8474-1465109384c2
-- title:
--   Phi Module: deg In eq
-- statement:
--   The Phi Module construction uses the deg In eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L170-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L170-L185

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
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
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (v : UnitOrd R φ) [Nontrivial R]

theorem GroundTheory.PAdicHodge.PhiModule.degIn_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b : Basis ι R M) (b' : Basis ι' R M)
    (Φ : M →ₛₗ[φ] M) (h : IsPhiModule Φ) : degIn v b Φ h = degIn v b' Φ h := by sorry
