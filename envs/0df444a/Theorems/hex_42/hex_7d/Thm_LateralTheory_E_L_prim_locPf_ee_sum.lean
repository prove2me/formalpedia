-- Prove2me | Theorems.hex_42.hex_7d.Thm_LateralTheory_E_L_prim_locPf_ee_sum
-- name    : LateralTheory.E.L_prim_locPf.ee_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:16.031149+00:00
-- url     : https://prove2.me/theorems/427de8dc-311c-5d74-ab54-d1ad0aecf686
-- title:
--   L prim loc Pf: ee sum
-- statement:
--   The L prim loc Pf construction uses the ee sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L89-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L89-L102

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

theorem LateralTheory.E.L_prim_locPf.ee_sum : ∑ a ∈ Finset.range q, ee ζ x a = 1 := by sorry
