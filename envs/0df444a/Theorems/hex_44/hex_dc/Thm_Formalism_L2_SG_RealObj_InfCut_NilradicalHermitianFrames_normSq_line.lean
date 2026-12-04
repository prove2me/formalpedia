-- Prove2me | Theorems.hex_44.hex_dc.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_normSq_line
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.normSq_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:05:35.197328+00:00
-- url     : https://prove2.me/theorems/44dc42c1-061d-595d-9002-5699de471cb1
-- title:
--   Nilradical Hermitian Frames: norm Sq line
-- statement:
--   The Nilradical Hermitian Frames construction uses the norm Sq line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L13-L17

import Mathlib
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
import Definitions.hex_93.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormSqLine
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.normSq_line (γ δ : ℂ) (t : ℝ) :
    Complex.normSq (γ + (t : ℂ) * δ) = Complex.normSq γ + t ^ 2 * Complex.normSq δ + 2 * t * (γ * conj δ).re := by sorry
