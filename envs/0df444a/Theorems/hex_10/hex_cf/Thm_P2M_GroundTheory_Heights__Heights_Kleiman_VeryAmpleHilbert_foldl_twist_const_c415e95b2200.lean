-- Prove2me | Theorems.hex_10.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_foldl_twist_const_c415e95b2200
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_foldl_twist_const_c415e95b2200
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:41.823127+00:00
-- url     : https://prove2.me/theorems/10cf0e12-7599-5a13-9050-e5538d848220
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert foldl twist const c415e95b2200: P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert foldl twist const c415e95b2200
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert foldl twist const c415e95b2200 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert foldl twist const c415e95b2200 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L73-L82

import Mathlib
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleHilbertSt
import Definitions.hex_36.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleSnapperSt
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow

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
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_foldl_twist_const_c415e95b2200 (Q : SubSystem k x Ω) {n : ℕ} (l : List (Fin n)) (m : ℕ) :
    l.foldl (fun F _ => F.twist Q) (Q.pow m) = Q.pow (m + l.length) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleHilbert».«foldl_twist_const» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_foldl_twist_const_c415e95b2200
