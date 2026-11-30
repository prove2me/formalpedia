-- Prove2me | Theorems.hex_31.hex_e2.Thm_Formalism_FourierDecayAlt_P_Fr2_frac
-- name    : Formalism.FourierDecayAlt.P.Fr2.frac
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T20:45:17.491808+00:00
-- url     : https://prove2.me/theorems/31e2c458-60bd-4add-a633-b50854751c00
-- title:
--   Fr2: frac
-- statement:
--   The Fr2 construction uses the frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleRecOfAdmissibleWord.lean#L355-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdmissibleRecOfAdmissibleWord.lean#L355-L363

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Finset Formalism.FourierDecayAlt.I Formalism.FourierDecayAlt.P.Interlace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr2

theorem Formalism.FourierDecayAlt.P.Fr2.frac (z : ℂ) (hz : z.im = 0) (a b : ℝ) (h : 0 < (z.re + a) * (z.re + b)) :
    Pos ((z + a) / (z + b)) := by sorry
