-- Prove2me | Theorems.hex_40.hex_b3.Thm_P2M_Formalism_FourierDecayAlt_P_Fr3_m__58fce9a2b273
-- name    : P2M_Formalism_FourierDecayAlt_P_Fr3_m__58fce9a2b273
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:01:09.219181+00:00
-- url     : https://prove2.me/theorems/40b35d43-0d61-4fac-ae10-3a616af48df2
-- title:
--   P2 M Formalism Fourier Decay Alt P Fr3 m  58fce9a2b273: P2 M Formalism Fourier Decay Alt P Fr3 m  58fce9a2b273
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Fr3 m  58fce9a2b273 construction uses the P2 M Formalism Fourier Decay Alt P Fr3 m  58fce9a2b273 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/L0ConstantPartCommute.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/L0ConstantPartCommute.lean#L52-L54

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr3
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)

theorem P2M_Formalism_FourierDecayAlt_P_Fr3_m__58fce9a2b273 : L.ζ ∈ zfns L := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Fr3».«mζ» := P2M_Formalism_FourierDecayAlt_P_Fr3_m__58fce9a2b273
