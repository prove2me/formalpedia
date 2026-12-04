-- Prove2me | Theorems.hex_15.hex_92.Thm_Formalism_FourierDecayAlt_P_PBL_psd_wsum
-- name    : Formalism.FourierDecayAlt.P.PBL.psd_wsum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:29:25.462052+00:00
-- url     : https://prove2.me/theorems/1592b8a3-24ba-5271-8225-befa4811e3fb
-- title:
--   PBL: psd wsum
-- statement:
--   The PBL construction uses the psd wsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeSubStates.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeSubStates.lean#L16-L22

import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
import Definitions.hex_b8.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeSubStates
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
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}

theorem Formalism.FourierDecayAlt.P.PBL.psd_wsum {ι : Type} [Fintype ι] (Y : Finset α) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (V : ι → α → H) :
    TB.PSDOn Y (fun P Q => ∑ i, (d i : ℂ) * gramH (V i) P Q) := by sorry
