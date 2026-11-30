-- Prove2me | Theorems.hex_06.hex_7d.Thm_LateralTheory_EtaleTrace_LSplitPf_Sch_epi
-- name    : LateralTheory.EtaleTrace.LSplitPf.Sch.epi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:40:47.362283+00:00
-- url     : https://prove2.me/theorems/067d59cd-cedf-4846-b47e-0e76bb557f06
-- title:
--   Sch: epi
-- statement:
--   The Sch construction uses the epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LocalSplitting/Cover2.lean#L58-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LocalSplitting/Cover2.lean#L58-L76

import Definitions.hex_a1.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LTwoEpiPf
import Definitions.hex_44.hex_92.Def_Development_EtaleCohomology_EtaleTrace_LDblPf
import Definitions.hex_6c.hex_db.Def_Development_EtaleCohomology_EtaleTrace_LocalSplitting_Cover2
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
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSplitPf LateralTheory.EtaleTrace.LSplitPf.Sch

theorem LateralTheory.EtaleTrace.LSplitPf.Sch.epi (R : Type) [CommRing R] {X : Scheme.{0}} (O1 O2 : X.Opens) (hcov : O1 ⊔ O2 = ⊤) (n) :
    Epi (biprod.desc ((free R).map ((sch.map O1.ι).app n)) ((free R).map ((sch.map O2.ι).app n))) := by sorry
