-- Prove2me | Theorems.hex_09.hex_99.Thm_LateralTheory_EtaleTrace_LEmptyPf_sec_subsingleton
-- name    : LateralTheory.EtaleTrace.LEmptyPf.sec_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:21.407072+00:00
-- url     : https://prove2.me/theorems/09996764-b605-5b37-a0db-0276d0d7dbd5
-- title:
--   LEmpty Pf: sec subsingleton
-- statement:
--   The LEmpty Pf construction uses the sec subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LEmptyPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LEmptyPf.lean#L8-L13

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_fa.hex_ac.Def_Development_EtaleCohomology_EtaleTrace_LEmptyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LEmptyPf

theorem LateralTheory.EtaleTrace.LEmptyPf.sec_subsingleton {R : Type} [CommRing R] (X : Scheme.{0}) [IsEmpty X] (F : Shv R) :
    Subsingleton (Sec F X) := by sorry
