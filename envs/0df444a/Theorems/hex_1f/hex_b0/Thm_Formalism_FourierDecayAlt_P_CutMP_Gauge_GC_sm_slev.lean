-- Prove2me | Theorems.hex_1f.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_sm_slev
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.sm_slev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:41:00.520047+00:00
-- url     : https://prove2.me/theorems/1fb00f5b-6a77-5acc-90fe-d9606e23a3a0
-- title:
--   GC: sm slev
-- statement:
--   The GC construction uses the sm slev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCSecMove.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCSecMove.lean#L31-L33

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_7a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGQLFam
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_df.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellInversePair
import Definitions.hex_b3.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCSecMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.sm_slev {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {h : B.Mat k r} (hh : h ∈ UWset k r z) :
    h ∈ Q.Slev k r z (Fin.last r) := by sorry
