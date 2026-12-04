-- Prove2me | Theorems.hex_12.hex_90.Thm_P2M_Formalism_FourierDecayAlt_P_PTieL_glue_zero__67bb9cf19695
-- name    : P2M_Formalism_FourierDecayAlt_P_PTieL_glue_zero__67bb9cf19695
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:36:04.376158+00:00
-- url     : https://prove2.me/theorems/1290b2a8-0da6-584f-a461-7cedb5946d42
-- title:
--   P2 M Formalism Fourier Decay Alt P PTie L glue zero  67bb9cf19695: P2 M Formalism Fourier Decay Alt P PTie L glue zero  67bb9cf19695
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PTie L glue zero  67bb9cf19695 construction uses the P2 M Formalism Fourier Decay Alt P PTie L glue zero  67bb9cf19695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelTransport.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelTransport.lean#L35-L38

import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_78.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteTransport
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB

theorem P2M_Formalism_FourierDecayAlt_P_PTieL_glue_zero__67bb9cf19695 {r : ℕ} (c : Fin r → ℂ) (c'' : Fin (r - 0) → ℂ) :
    P5.glue (⟨0, by omega⟩ : Fin (r + 1)) c (PTie.shiftCf ⟨0, by omega⟩ c'') = c'' := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PTieL».«glue_zero'» := P2M_Formalism_FourierDecayAlt_P_PTieL_glue_zero__67bb9cf19695
