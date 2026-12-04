-- Prove2me | Theorems.hex_38.hex_a7.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_diagDC_core
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.diagDC_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:36:52.054187+00:00
-- url     : https://prove2.me/theorems/38a7685d-b446-5a57-8fad-dead87d77a45
-- title:
--   Unitary Isometries: diag DC core
-- statement:
--   The Unitary Isometries construction uses the diag DC core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L105-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianZZEqNeg.lean#L105-L214

import Mathlib
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.diagDC_core (sc : ℝ) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' : ℝ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hez' : ∀ a, hJ ε (e a) z' = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hzz' : hJ ε z' z' = -(T' : ℂ))
    (c : Fin (r + 1) → ℂ) (hc : ∀ l, c l ≠ 0) (hG : 0 < Gv T T' (Matrix.diagonal c))
    (g g' : Formalism.REAL.UJ ε)
    (h1 : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g) = Matrix.diagonal c)
    (h2 : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g') = Matrix.diagonal c) :
    ∃ s : Formalism.REAL.UJ ε, (∀ a, Formalism.MainNotions.S.uMat s *ᵥ e a = e a) ∧ Formalism.MainNotions.S.uMat s *ᵥ z = z ∧
      ∀ b, Formalism.MainNotions.S.uMat s *ᵥ (Formalism.MainNotions.S.uMat g *ᵥ famSc sc e z' b) = Formalism.MainNotions.S.uMat g' *ᵥ famSc sc e z' b := by sorry
