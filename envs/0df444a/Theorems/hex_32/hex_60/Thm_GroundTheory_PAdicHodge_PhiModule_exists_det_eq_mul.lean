-- Prove2me | Theorems.hex_32.hex_60.Thm_GroundTheory_PAdicHodge_PhiModule_exists_det_eq_mul
-- name    : GroundTheory.PAdicHodge.PhiModule.exists_det_eq_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:52.996517+00:00
-- url     : https://prove2.me/theorems/32601c21-cdd1-59e8-87dd-81fe14725533
-- title:
--   Phi Module: exists det eq mul
-- statement:
--   The Phi Module construction uses the exists det eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L135-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L135-L150

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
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
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]

theorem GroundTheory.PAdicHodge.PhiModule.exists_det_eq_mul (Φ : M →ₛₗ[φ] M) (N : Submodule R M) (h : IsStable Φ N)
    [Module.IsTorsionFree R (M ⧸ N)] [Module.Free R N] [Module.Finite R N]
    [Module.Free R (M ⧸ N)] :
    ∃ b : Basis (Module.Free.ChooseBasisIndex R N ⊕ Module.Free.ChooseBasisIndex R (M ⧸ N)) R M,
      (phiMatrix b Φ).det = (phiMatrix (Module.Free.chooseBasis R N) (restrict Φ N h)).det *
        (phiMatrix (Module.Free.chooseBasis R (M ⧸ N)) (quot Φ N h)).det := by sorry
