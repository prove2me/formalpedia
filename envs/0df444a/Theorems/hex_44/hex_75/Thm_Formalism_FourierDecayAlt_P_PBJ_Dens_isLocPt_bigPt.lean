-- Prove2me | Theorems.hex_44.hex_75.Thm_Formalism_FourierDecayAlt_P_PBJ_Dens_isLocPt_bigPt
-- name    : Formalism.FourierDecayAlt.P.PBJ.Dens.isLocPt_bigPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:21.895227+00:00
-- url     : https://prove2.me/theorems/447507c4-389f-5181-b27b-9cb4067431d5
-- title:
--   Dens: is Loc Pt big Pt
-- statement:
--   The Dens construction uses the is Loc Pt big Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DensityConstantOfParts.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DensityConstantOfParts.lean#L40-L46

import Definitions.hex_4d.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensity
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ
open Formalism.FourierDecayAlt.P.PBJ.Dens

theorem Formalism.FourierDecayAlt.P.PBJ.Dens.isLocPt_bigPt {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) : D.IsLocPt (bigPt d) n := by sorry
