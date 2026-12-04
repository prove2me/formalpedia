-- Prove2me | Theorems.hex_2e.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_uCv_gauge
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.uCv_gauge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:20:54.49231+00:00
-- url     : https://prove2.me/theorems/2eb17d58-414c-50e7-a060-3fe7db4f9d7a
-- title:
--   Step B: u Cv gauge
-- statement:
--   The Step B construction uses the u Cv gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepB.lean#L204-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepB.lean#L204-L211

import Definitions.hex_0c.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepBRules
import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_4c.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.uCv_gauge (l : ℕ) (hl : l < r) (Y : ℂ) :
    Q.uC k r (Fin.last r) Y - 1 - ((r - l - 1 + k : ℕ) : ℂ) = Y - ((Mdim k r ⟨l, hl⟩ - 1 : ℕ) : ℂ) / 2 := by sorry
