-- Prove2me | Theorems.hex_33.hex_e5.Thm_GroundTheory_PAdicHodge_PhiModule_toMatrix_mul_phiMatrix
-- name    : GroundTheory.PAdicHodge.PhiModule.toMatrix_mul_phiMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:10:13.29139+00:00
-- url     : https://prove2.me/theorems/33e55db4-2e49-4a52-9479-fcf737cf15be
-- title:
--   Phi Module: to Matrix mul phi Matrix
-- statement:
--   The Phi Module construction uses the to Matrix mul phi Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L80-L90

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

theorem GroundTheory.PAdicHodge.PhiModule.toMatrix_mul_phiMatrix (b b' : Basis ι R M) (Φ : M →ₛₗ[φ] M) :
    b.toMatrix b' * phiMatrix b' Φ = phiMatrix b Φ * (b.toMatrix b').map φ := by sorry
