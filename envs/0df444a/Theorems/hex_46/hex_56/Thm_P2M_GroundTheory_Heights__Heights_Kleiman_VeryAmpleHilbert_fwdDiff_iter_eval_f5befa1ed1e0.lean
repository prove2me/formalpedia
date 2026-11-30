-- Prove2me | Theorems.hex_46.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_fwdDiff_iter_eval_f5befa1ed1e0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_fwdDiff_iter_eval_f5befa1ed1e0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:41.596376+00:00
-- url     : https://prove2.me/theorems/4656c765-208d-500d-9c39-b8a0d7abf97b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert fwd Diff iter eval f5befa1ed1e0: P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert fwd Diff iter eval f5befa1ed1e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert fwd Diff iter eval f5befa1ed1e0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert fwd Diff iter eval f5befa1ed1e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L53-L61

import Mathlib
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleHilbertSt
import Definitions.hex_36.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleSnapperSt
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleHilbert

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_fwdDiff_iter_eval_f5befa1ed1e0 (p : Polynomial ℚ) (e : ℕ) (hp : p.natDegree ≤ e) (y : ℚ) :
    (fwdDiff 1)^[e] p.eval y = e.factorial * p.coeff e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleHilbert».«fwdDiff_iter_eval» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_fwdDiff_iter_eval_f5befa1ed1e0
