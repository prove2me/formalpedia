-- Prove2me | Theorems.hex_02.hex_97.Thm_LateralTheory_EtaleFoundations_columnPf_loc_bind
-- name    : LateralTheory.EtaleFoundations.columnPf.loc_bind
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:14.629423+00:00
-- url     : https://prove2.me/theorems/0297abca-7ae0-44af-9733-edb02ccd3b49
-- title:
--   column Pf: loc bind
-- statement:
--   The column Pf construction uses the loc bind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L22-L30

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_f8.Def_Development_EtaleCohomology_TateTwists_columnPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.columnPf

theorem LateralTheory.EtaleFoundations.columnPf.loc_bind {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} {Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop}
    (h : Loc U P) (hPQ : ∀ V g, P V g → Loc V fun W k => Q W (k ≫ g)) : Loc U Q := by sorry
