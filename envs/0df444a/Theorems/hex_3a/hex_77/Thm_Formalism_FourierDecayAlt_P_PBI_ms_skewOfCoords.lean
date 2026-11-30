-- Prove2me | Theorems.hex_3a.hex_77.Thm_Formalism_FourierDecayAlt_P_PBI_ms_skewOfCoords
-- name    : Formalism.FourierDecayAlt.P.PBI.ms_skewOfCoords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:38:26.609091+00:00
-- url     : https://prove2.me/theorems/3a777c35-b285-52e7-8e70-6296477a16b1
-- title:
--   PBI: ms skew Of Coords
-- statement:
--   The PBI construction uses the ms skew Of Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L110-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L110-L139

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.ms_skewOfCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {S : E → Matrix (Fin j) (Fin j) ℂ} (hS : MS S x) : MS (fun y => skewOf (skewCoords (S y))) x := by sorry
