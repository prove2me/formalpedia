-- Prove2me | Theorems.hex_44.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_AC_hasCompactSupport_rho
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AC.hasCompactSupport_rho
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:31.376283+00:00
-- url     : https://prove2.me/theorems/443630b2-9f97-5fb5-9e0e-a96d507bb32b
-- title:
--   AC: has Compact Support rho
-- statement:
--   The AC construction uses the has Compact Support rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableAdjIntAsm.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableAdjIntAsm.lean#L14-L37

import Definitions.hex_24.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableFormAdj
import Definitions.hex_05.hex_bb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FiniteSumLocalExpansion
import Definitions.hex_18.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjIntAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AC.hasCompactSupport_rho (D : B.RealPlaceData k r Wp Wq) {q : B.SS k r} (hq : D.inSS q)
    {F : B.Mat k r → (Wq →L[ℂ] Wp)} (hF : HasCompactSupport F) : HasCompactSupport (B.rho D q F) := by sorry
