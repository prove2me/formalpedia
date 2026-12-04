-- Prove2me | Theorems.hex_2e.hex_49.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_inUJ_conj
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.inUJ_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:11:25.639185+00:00
-- url     : https://prove2.me/theorems/2e4992ea-5f57-5ade-a0e4-206d28d44470
-- title:
--   JL: in UJ conj
-- statement:
--   The JL construction uses the in UJ conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HaarOnSkOfB.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HaarOnSkOfB.lean#L33-L43

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_8e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarOnSkOfB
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.inUJ_conj {n : ℕ} {ε : Fin n → Bool} {H : Matrix (Fin n) (Fin n) ℂ} {P B : Matrix (Fin n) (Fin n) ℂ}
    (hPJ : Pᴴ * Formalism.REAL.Jm ε * P = H) (hP : IsUnit P.det) (hB : Bᴴ * H * B = H) :
    Formalism.REAL.inUJ ε (P * B * P⁻¹) := by sorry
