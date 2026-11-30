-- Prove2me | Theorems.hex_22.hex_4f.Thm_LateralTheory_E_FlatMonoLimPf_exists_lift
-- name    : LateralTheory.E.FlatMonoLimPf.exists_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:07.664153+00:00
-- url     : https://prove2.me/theorems/224f0439-c80f-5f88-97a3-2d62b73ed46b
-- title:
--   Flat Mono Lim Pf: exists lift
-- statement:
--   The Flat Mono Lim Pf construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FlatMonoLimPf.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FlatMonoLimPf.lean#L8-L16

import Definitions.hex_c2.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_NbIsoPf
import Definitions.hex_d7.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_FlatMonoLimPf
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
open LateralTheory LateralTheory.E LateralTheory.E.FlatMonoLimPf

theorem LateralTheory.E.FlatMonoLimPf.exists_lift {X Y T : Scheme.{0}} (m : X ⟶ Y) [Mono m] [Flat m] [QuasiCompact m] (t : T ⟶ Y)
    (h : Set.range t ⊆ Set.range m) : ∃ b : T ⟶ X, b ≫ m = t := by sorry
