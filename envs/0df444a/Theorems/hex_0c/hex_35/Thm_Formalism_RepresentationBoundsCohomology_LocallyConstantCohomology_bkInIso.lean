-- Prove2me | Theorems.hex_0c.hex_35.Thm_Formalism_RepresentationBoundsCohomology_LocallyConstantCohomology_bkInIso
-- name    : Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.bkInIso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:34:44.359744+00:00
-- url     : https://prove2.me/theorems/0c35e713-52e4-49b1-860c-45d76075251b
-- title:
--   Locally Constant Cohomology: bk In Iso
-- statement:
--   The Locally Constant Cohomology construction uses the bk In Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/ShapeRowIsomorphisms/ShapeRowProofs/BkInRow.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/ShapeRowIsomorphisms/ShapeRowProofs/BkInRow.lean#L14-L30

import Definitions.hex_39.hex_19.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_StatBKInIso
import Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
import Definitions.hex_83.hex_96.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_BkInRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.T2
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc RealLatG fracBilinear)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology

theorem Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.bkInIso : StatBKInIso := by sorry
