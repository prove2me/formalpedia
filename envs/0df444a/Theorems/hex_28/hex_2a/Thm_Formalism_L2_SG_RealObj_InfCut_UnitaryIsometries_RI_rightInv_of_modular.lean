-- Prove2me | Theorems.hex_28.hex_2a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_RI_rightInv_of_modular
-- name    : Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.RI.rightInv_of_modular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:05:55.85018+00:00
-- url     : https://prove2.me/theorems/282a7904-024c-54a2-845b-2c3fb9aa84f4
-- title:
--   RI: right Inv of modular
-- statement:
--   The RI construction uses the right Inv of modular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RightInvOfModular.lean#L84-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RightInvOfModular.lean#L84-L131

import Mathlib
import Definitions.hex_74.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EqOneOfZpowMem
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_b2.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightInvOfModular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology Filter Matrix
open scoped ENNReal NNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.RI
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ} (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ)
variable {ε e z}
local notation "SS" => (SG ε e z)

theorem Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.RI.rightInv_of_modular (hΔ : ∀ s : SS, Measure.modularCharacterFun s = 1)
    (μ : Measure (Formalism.REAL.UJ ε)) (hμ : IsHaarS (SLoc ε e z) μ) :
    ∀ s ∈ SLoc ε e z, μ.map (· * s) = μ := by sorry
