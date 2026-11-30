-- Prove2me | Theorems.hex_19.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:12:08.494488+00:00
-- url     : https://prove2.me/theorems/19eb3363-53fe-54b6-88d4-429322d5a76b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval homog e217b6fb2c16: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval homog e217b6fb2c16
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval homog e217b6fb2c16 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms aeval homog e217b6fb2c16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L39-L49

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16 {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} (l : Fin (D + 1) → Ω) (k : Fin (D + 1))
    (hk : l k ≠ 0) (G : MvPolynomial (Fin (D + 1)) ℚ) {N : ℕ} (hN : G.totalDegree ≤ N) :
    aeval l (homog k N G) = l k ^ N * aeval (fun i => l i / l k) G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«aeval_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16
