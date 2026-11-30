-- Prove2me | Theorems.hex_29.hex_d0.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FK_gPoly_LU
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.FK.gPoly_LU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:47.08848+00:00
-- url     : https://prove2.me/theorems/29d02c7d-d294-5976-af7e-af10b0ef7c32
-- title:
--   FK: g Poly LU
-- statement:
--   The FK construction uses the g Poly LU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FibreIntegralCells.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FibreIntegralCells.lean#L25-L44

import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_f3.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreIntegralCells
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.FK
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.FK.gPoly_LU (TT : ℝ) {L M U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hL : L ∈ C2.LTset (r + 1))
    (hU : U ∈ C2.UTset (r + 1)) : PBI.gPoly TT (L * M * U) = PBI.gPoly TT M := by sorry
