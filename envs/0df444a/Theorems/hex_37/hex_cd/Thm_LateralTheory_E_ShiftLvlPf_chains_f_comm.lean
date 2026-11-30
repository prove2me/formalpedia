-- Prove2me | Theorems.hex_37.hex_cd.Thm_LateralTheory_E_ShiftLvlPf_chains_f_comm
-- name    : LateralTheory.E.ShiftLvlPf.chains_f_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:32.950658+00:00
-- url     : https://prove2.me/theorems/37cd5af2-0201-4050-bf9a-b0f0d0f11fbe
-- title:
--   Shift Lvl Pf: chains f comm
-- statement:
--   The Shift Lvl Pf construction uses the chains f comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L55-L65

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_7c.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_ShiftLvlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.ShiftLvlPf
universe u v

theorem LateralTheory.E.ShiftLvlPf.chains_f_comm (R : Type) [CommRing R] {E₀ E : Spc} (g : E₀ ⟶ E) (p : ℕ) :
    ((chains R).map g).f (-(p : ℤ)) ≫ (chainsXIso R E p).hom =
      (chainsXIso R E₀ p).hom ≫ (free R).map (g.app (op (SimplexCategory.mk p))) := by sorry
