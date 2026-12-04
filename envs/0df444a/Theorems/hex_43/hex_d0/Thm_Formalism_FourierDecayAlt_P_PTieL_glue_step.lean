-- Prove2me | Theorems.hex_43.hex_d0.Thm_Formalism_FourierDecayAlt_P_PTieL_glue_step
-- name    : Formalism.FourierDecayAlt.P.PTieL.glue_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:08:34.102195+00:00
-- url     : https://prove2.me/theorems/43d0d5e5-ef39-57d8-b8ea-db6282c93750
-- title:
--   PTie L: glue step
-- statement:
--   The PTie L construction uses the glue step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelTransport.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelTransport.lean#L40-L60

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

theorem Formalism.FourierDecayAlt.P.PTieL.glue_step {r : ℕ} (j : ℕ) (hj : j + 1 ≤ r) (c : Fin r → ℂ) (c'' : Fin (r - (j + 1)) → ℂ)
    (hn : r - j = 1 + (r - (j + 1))) :
    P5.glue (⟨j, by omega⟩ : Fin (r + 1)) c
        (PTie.shiftCf ⟨j, by omega⟩ (fun l => consC (c ⟨j, by omega⟩) c'' (Fin.cast hn l))) =
      P5.glue (⟨j + 1, by omega⟩ : Fin (r + 1)) c (PTie.shiftCf ⟨j + 1, by omega⟩ c'') := by sorry
