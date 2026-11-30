-- Prove2me | Theorems.hex_08.hex_f3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RvB_det_updateRow_sum__81ec07121cb3
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_RvB_det_updateRow_sum__81ec07121cb3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:50:44.917247+00:00
-- url     : https://prove2.me/theorems/08f3bb6f-6101-588d-9a99-f9c426ce431a
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Rv B det update Row sum  81ec07121cb3: P2 M Formalism Fourier Decay Alt P Cut MP Rv B det update Row sum  81ec07121cb3
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Rv B det update Row sum  81ec07121cb3 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Rv B det update Row sum  81ec07121cb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L191-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L191-L200

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_RvB_det_updateRow_sum__81ec07121cb3 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) {ι : Type} (s : Finset ι)
    (a : ι → ℂ) (v : ι → Fin m → ℂ) :
    (A.updateRow i (∑ t ∈ s, a t • v t)).det = ∑ t ∈ s, a t * (A.updateRow i (v t)).det := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«RvB».«det_updateRow_sum'» := P2M_Formalism_FourierDecayAlt_P_CutMP_RvB_det_updateRow_sum__81ec07121cb3
