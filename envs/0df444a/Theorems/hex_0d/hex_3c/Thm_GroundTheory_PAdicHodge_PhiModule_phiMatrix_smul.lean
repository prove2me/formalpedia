-- Prove2me | Theorems.hex_0d.hex_3c.Thm_GroundTheory_PAdicHodge_PhiModule_phiMatrix_smul
-- name    : GroundTheory.PAdicHodge.PhiModule.phiMatrix_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:13:14.279225+00:00
-- url     : https://prove2.me/theorems/0d3c46a7-782b-4d2c-8ff0-2038aa5775e6
-- title:
--   Phi Module: phi Matrix smul
-- statement:
--   The Phi Module construction uses the phi Matrix smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L200-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L200-L203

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
variable [Module.Free R M] [Module.Finite R M]

theorem GroundTheory.PAdicHodge.PhiModule.phiMatrix_smul (b : Basis ι R M) (c : R) (Φ : M →ₛₗ[φ] M) :
    phiMatrix b (c • Φ) = c • phiMatrix b Φ := by sorry
