-- Prove2me | Theorems.hex_11.hex_27.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_eichL_apply
-- name    : Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.eichL_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:20:56.259342+00:00
-- url     : https://prove2.me/theorems/1127116e-58ae-55be-84d3-62083d5bf39e
-- title:
--   Real Hermitian Forms: eich L apply
-- statement:
--   The Real Hermitian Forms construction uses the eich L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RealHermitianForms.lean#L107-L108

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.eichL_apply (u w : Fin n → ℂ) (κ : ℂ) (x : Fin n → ℂ) :
    eichL ε u w κ x = x + hJ ε w x • u - hJ ε u x • w + (κ * hJ ε u x) • u := by sorry
