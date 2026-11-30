-- Prove2me | Theorems.hex_2d.hex_84.Thm_Formalism_FourierDecayAlt_P_PBM_leviElement_inv
-- name    : Formalism.FourierDecayAlt.P.PBM.leviElement_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:31:29.961622+00:00
-- url     : https://prove2.me/theorems/2d849bdc-b174-538f-9f9e-9b6543f9dcc4
-- title:
--   PBM: levi Element inv
-- statement:
--   The PBM construction uses the levi Element inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StrictUpperNeg.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StrictUpperNeg.lean#L168-L170

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.leviElement_inv (q : Matrix (Fin j) (Fin j) ℂ) (hq : IsUnit q.det) : (U.muP k j ρ q)⁻¹ = U.muP k j ρ q⁻¹ := by sorry
