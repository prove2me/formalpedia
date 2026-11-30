-- Prove2me | Theorems.hex_2f.hex_cf.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_fix
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.tv_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:07:30.851558+00:00
-- url     : https://prove2.me/theorems/2fcf796f-3d98-448a-87f9-9e6e13bba222
-- title:
--   Unitary Isometries: tv fix
-- statement:
--   The Unitary Isometries construction uses the tv fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UnitaryIsometries.lean#L142-L143

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.tv_fix (u : Fin n → ℂ) (ξ : ℂ) {p : Fin n → ℂ} (hp : hJ ε u p = 0) : tv ε u ξ *ᵥ p = p := by sorry
