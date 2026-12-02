-- Prove2me | Theorems.hex_45.hex_8d.Thm_LateralTheory_E_ColimPf_et_comp
-- name    : LateralTheory.E.ColimPf.et_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:14.688454+00:00
-- url     : https://prove2.me/theorems/458dc384-42af-56f5-9bdb-90344a9e3432
-- title:
--   Colim Pf: et comp
-- statement:
--   The Colim Pf construction uses the et comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselColimits.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselColimits.lean#L25-L28

import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
import Definitions.hex_7d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.SHLocPf
open LateralTheory LateralTheory.E LateralTheory.E.ColimPf

theorem LateralTheory.E.ColimPf.et_comp {A B C : CommRingCat.{0}} {g : A ⟶ B} {e : B ⟶ C} (hg : Et g) (he : Et e) : Et (g ≫ e) := by sorry
