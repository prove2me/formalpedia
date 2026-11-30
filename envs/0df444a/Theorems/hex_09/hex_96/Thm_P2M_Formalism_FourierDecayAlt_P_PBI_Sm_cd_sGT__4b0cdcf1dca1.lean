-- Prove2me | Theorems.hex_09.hex_96.Thm_P2M_Formalism_FourierDecayAlt_P_PBI_Sm_cd_sGT__4b0cdcf1dca1
-- name    : P2M_Formalism_FourierDecayAlt_P_PBI_Sm_cd_sGT__4b0cdcf1dca1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:41.915749+00:00
-- url     : https://prove2.me/theorems/0996e195-2a0d-5316-82a7-ccd18db0725e
-- title:
--   P2 M Formalism Fourier Decay Alt P PBI Sm cd s GT  4b0cdcf1dca1: P2 M Formalism Fourier Decay Alt P PBI Sm cd s GT  4b0cdcf1dca1
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBI Sm cd s GT  4b0cdcf1dca1 construction uses the P2 M Formalism Fourier Decay Alt P PBI Sm cd s GT  4b0cdcf1dca1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L153-L155

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU

theorem P2M_Formalism_FourierDecayAlt_P_PBI_Sm_cd_sGT__4b0cdcf1dca1 : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => sGT' T T' (Matrix.of Z)) Z0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBI».«Sm».«cd_sGT'» := P2M_Formalism_FourierDecayAlt_P_PBI_Sm_cd_sGT__4b0cdcf1dca1
