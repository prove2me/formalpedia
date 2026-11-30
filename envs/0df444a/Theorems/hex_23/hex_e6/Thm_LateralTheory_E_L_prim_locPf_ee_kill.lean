-- Prove2me | Theorems.hex_23.hex_e6.Thm_LateralTheory_E_L_prim_locPf_ee_kill
-- name    : LateralTheory.E.L_prim_locPf.ee_kill
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:11.152788+00:00
-- url     : https://prove2.me/theorems/23e6ede1-c36e-57bb-8e06-e37d4f648727
-- title:
--   L prim loc Pf: ee kill
-- statement:
--   The L prim loc Pf construction uses the ee kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L61-L70

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (x : A)

theorem LateralTheory.E.L_prim_locPf.ee_kill (hx : x ^ q = 1) (a : ℕ) : ee ζ x a * (x - ζ.1 ^ a) = 0 := by sorry
