-- Prove2me | Theorems.hex_26.hex_0a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_famSc_shift
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.famSc_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:57.5135+00:00
-- url     : https://prove2.me/theorems/260a29d2-1d8b-5db5-ac8a-08d2364c2f40
-- title:
--   JL: fam Sc shift
-- statement:
--   The JL construction uses the fam Sc shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ExistsPowMulPredGe.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ExistsPowMulPredGe.lean#L243-L247

import Mathlib
import Definitions.hex_60.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacLocOfHpk
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_50.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ExistsPowMulPredGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
variable {n r k : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z z' : Fin n → ℂ} {T T' : ℝ}

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.famSc_shift (g : Formalism.REAL.UJ ε) (z'' : Fin n → ℂ) (he : ∀ a, uMat g *ᵥ e a = e a)
    (hz : uMat g *ᵥ z' = z'') (sc : ℝ) (b : Fin (r + 1)) : uMat g *ᵥ famSc sc e z' b = famSc sc e z'' b := by sorry
