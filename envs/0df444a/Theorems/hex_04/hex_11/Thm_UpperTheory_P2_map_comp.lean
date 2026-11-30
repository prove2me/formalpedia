-- Prove2me | Theorems.hex_04.hex_11.Thm_UpperTheory_P2_map_comp
-- name    : UpperTheory.P2.map_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:54.615168+00:00
-- url     : https://prove2.me/theorems/04110927-6890-5e2e-ba8e-8fe334216107
-- title:
--   P2: map comp
-- statement:
--   The P2 construction uses the map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L120-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L120-L120

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}

theorem UpperTheory.P2.map_comp {E'' : Spc} (f : E ⟶ E') (f' : E' ⟶ E'') (x : Sx E p T) : x.map (f ≫ f') = (x.map f).map f' := by sorry
