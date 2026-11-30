-- Prove2me | Theorems.hex_45.hex_90.Thm_LateralTheory_E_LocSecPf_LocSec_of
-- name    : LateralTheory.E.LocSecPf.LocSec_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:33.874555+00:00
-- url     : https://prove2.me/theorems/4590054b-f6ea-4ac0-aea2-67bed53c42e6
-- title:
--   Loc Sec Pf: Loc Sec of
-- statement:
--   The Loc Sec Pf construction uses the Loc Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPf.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPf.lean#L17-L21

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Definitions.hex_20.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPf

theorem LateralTheory.E.LocSecPf.LocSec_of (hA : LocSecA) (hB : LocSecB) : LateralTheory.E.LeafLocPf.LocSec := by sorry
