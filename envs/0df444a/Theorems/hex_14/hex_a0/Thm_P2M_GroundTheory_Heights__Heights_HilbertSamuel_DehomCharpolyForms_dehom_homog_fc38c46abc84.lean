-- Prove2me | Theorems.hex_14.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_dehom_homog_fc38c46abc84
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_dehom_homog_fc38c46abc84
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:15.780556+00:00
-- url     : https://prove2.me/theorems/14a00b20-9a40-52f4-80cd-f7660a56c857
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms dehom homog fc38c46abc84: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms dehom homog fc38c46abc84
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms dehom homog fc38c46abc84 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms dehom homog fc38c46abc84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L51-L54

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_dehom_homog_fc38c46abc84 {D : ℕ} (k : Fin (D + 1)) {N : ℕ} (G : MvPolynomial (Fin (D + 1)) ℚ)
    (hN : G.totalDegree ≤ N) : PullFormsGeneric.dehom k (homog k N G) = PullFormsGeneric.dehom k G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«dehom_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_dehom_homog_fc38c46abc84
