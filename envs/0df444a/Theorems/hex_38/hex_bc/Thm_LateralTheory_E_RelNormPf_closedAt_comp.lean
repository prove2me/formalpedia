-- Prove2me | Theorems.hex_38.hex_bc.Thm_LateralTheory_E_RelNormPf_closedAt_comp
-- name    : LateralTheory.E.RelNormPf.closedAt_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:22.191551+00:00
-- url     : https://prove2.me/theorems/38bc9922-5304-5a79-92e2-f2a6c29b79be
-- title:
--   Rel Norm Pf: closed At comp
-- statement:
--   The Rel Norm Pf construction uses the closed At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPf.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPf.lean#L8-L14

import Definitions.hex_d0.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfAff
import Definitions.hex_19.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf

theorem LateralTheory.E.RelNormPf.closedAt_comp {X N T : Scheme.{0}} (c' : X ⟶ N) (k' : N ⟶ T) (V : T.Opens)
    (h : ClosedAt c' (k' ⁻¹ᵁ V)) (hs : Function.Surjective (k'.app V)) : ClosedAt (c' ≫ k') V := by sorry
