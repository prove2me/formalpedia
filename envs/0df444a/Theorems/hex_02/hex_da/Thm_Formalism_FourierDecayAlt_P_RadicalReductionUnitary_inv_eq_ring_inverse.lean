-- Prove2me | Theorems.hex_02.hex_da.Thm_Formalism_FourierDecayAlt_P_RadicalReductionUnitary_inv_eq_ring_inverse
-- name    : Formalism.FourierDecayAlt.P.RadicalReductionUnitary.inv_eq_ring_inverse
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:59:58.276052+00:00
-- url     : https://prove2.me/theorems/02dad06b-d555-5a02-a295-295707a4f858
-- title:
--   Radical Reduction Unitary: inv eq ring inverse
-- statement:
--   The Radical Reduction Unitary construction uses the inv eq ring inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionUnitary.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionUnitary.lean#L16-L19

import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
import Definitions.hex_e4.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RadicalReductionUnitary
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P.NFRadRedL
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.RadicalReductionUnitary.inv_eq_ring_inverse (A : Q.Mx k r) : A⁻¹ = Ring.inverse A := by sorry
