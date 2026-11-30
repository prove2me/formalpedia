-- Prove2me | Theorems.hex_0a.hex_5c.Thm_Formalism_FourierDecayAlt_P_unitriangular_eq_one_of_minors_nonzero
-- name    : Formalism.FourierDecayAlt.P.unitriangular_eq_one_of_minors_nonzero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:48:11.375255+00:00
-- url     : https://prove2.me/theorems/0a5c86db-2259-5315-a2e4-d3178f84d206
-- title:
--   P: unitriangular eq one of minors nonzero
-- statement:
--   The P construction uses the unitriangular eq one of minors nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnitriangularEqOneOfMinorsNonzero.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnitriangularEqOneOfMinorsNonzero.lean#L15-L35

import Definitions.hex_aa.hex_60.Def_Formalism_HermitianCurvature_LemmaDensOfSteps
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnitriangularEqOneOfMinorsNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni isUpUni_mul isLowUni_mul isLowUni_det)

theorem Formalism.FourierDecayAlt.P.unitriangular_eq_one_of_minors_nonzero {m : ℕ} {Z u u' : Matrix (Fin m) (Fin m) ℂ} (hu : u ∈ C2.UTset m) (hu' : u' ∈ C2.UTset m)
    (h : uᴴ * Z * u' = Z)
    (hZ : ∀ (l : ℕ) (hl : l ≤ m), (Z.submatrix (Fin.castLE hl) (Fin.castLE hl)).det ≠ 0) : u = 1 := by sorry
