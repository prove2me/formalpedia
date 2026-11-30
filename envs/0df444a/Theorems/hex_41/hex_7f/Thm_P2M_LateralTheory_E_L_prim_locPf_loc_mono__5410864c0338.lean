-- Prove2me | Theorems.hex_41.hex_7f.Thm_P2M_LateralTheory_E_L_prim_locPf_loc_mono__5410864c0338
-- name    : P2M_LateralTheory_E_L_prim_locPf_loc_mono__5410864c0338
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:09.648189+00:00
-- url     : https://prove2.me/theorems/417f7269-5524-564b-a4f3-871b1c20d2b0
-- title:
--   P2 M Lateral Theory E L prim loc Pf loc mono  5410864c0338: P2 M Lateral Theory E L prim loc Pf loc mono  5410864c0338
-- statement:
--   The P2 M Lateral Theory E L prim loc Pf loc mono  5410864c0338 construction uses the P2 M Lateral Theory E L prim loc Pf loc mono  5410864c0338 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L175-L178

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

theorem P2M_LateralTheory_E_L_prim_locPf_loc_mono__5410864c0338 {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : Loc U P)
    (hPQ : ∀ V g, P V g → Q V g) : Loc U Q := by sorry

alias «LateralTheory».«E».«L_prim_locPf».«loc_mono'» := P2M_LateralTheory_E_L_prim_locPf_loc_mono__5410864c0338
