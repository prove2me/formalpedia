-- Prove2me | Theorems.hex_33.hex_a4.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_loc_bind
-- name    : LateralTheory.EtaleFoundations.TwSecLocPf.loc_bind
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:40:35.706754+00:00
-- url     : https://prove2.me/theorems/33a4f19f-df5f-57bb-a4f9-ba11117f45a9
-- title:
--   Tw Sec Loc Pf: loc bind
-- statement:
--   The Tw Sec Loc Pf construction uses the loc bind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfR.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfR.lean#L22-L28

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_11.hex_2f.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSecLocPf

theorem LateralTheory.EtaleFoundations.TwSecLocPf.loc_bind {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} {Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop}
    (hP : Loc U P) (hQ : ∀ V (g : V ⟶ U), P V g → Loc V fun W h => Q W (h ≫ g)) : Loc U Q := by sorry
