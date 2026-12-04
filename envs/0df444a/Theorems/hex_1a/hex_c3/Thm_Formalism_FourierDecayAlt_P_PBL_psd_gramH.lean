-- Prove2me | Theorems.hex_1a.hex_c3.Thm_Formalism_FourierDecayAlt_P_PBL_psd_gramH
-- name    : Formalism.FourierDecayAlt.P.PBL.psd_gramH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:04:47.344637+00:00
-- url     : https://prove2.me/theorems/1ac388a3-9c4f-53b2-be2e-fe0896a639d3
-- title:
--   PBL: psd gram H
-- statement:
--   The PBL construction uses the psd gram H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeZeroOfPsd.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeZeroOfPsd.lean#L24-L28

import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}

theorem Formalism.FourierDecayAlt.P.PBL.psd_gramH (Y : Finset α) (h : α → H) : TB.PSDOn Y (gramH h) := by sorry
