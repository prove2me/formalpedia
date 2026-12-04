-- Prove2me | Theorems.hex_48.hex_77.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_En_JF_smul__b7cadca5e560
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_En_JF_smul__b7cadca5e560
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:39:25.977029+00:00
-- url     : https://prove2.me/theorems/48774569-3e29-5494-be93-0c6bbc2d13c6
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP En JF smul  b7cadca5e560: P2 M Formalism Fourier Decay Alt P Cut MP En JF smul  b7cadca5e560
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP En JF smul  b7cadca5e560 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP En JF smul  b7cadca5e560 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEnBesselFold.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEnBesselFold.lean#L27-L34

import Definitions.hex_5c.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCut
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_f2.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBesselEigen
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_38.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBesselFold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.En
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_En_JF_smul__b7cadca5e560 {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (c : ℂ)
    (G : B.Mat k r → (Wq →L[ℂ] Wp)) (g : B.Mat k r) : B.JF D (c • G) g = c • B.JF D G g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«En».«JF_smul'» := P2M_Formalism_FourierDecayAlt_P_CutMP_En_JF_smul__b7cadca5e560
