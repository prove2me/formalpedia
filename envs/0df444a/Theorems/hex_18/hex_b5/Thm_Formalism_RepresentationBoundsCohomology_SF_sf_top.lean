-- Prove2me | Theorems.hex_18.hex_b5.Thm_Formalism_RepresentationBoundsCohomology_SF_sf_top
-- name    : Formalism.RepresentationBoundsCohomology.SF.sf_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:34:53.670714+00:00
-- url     : https://prove2.me/theorems/18b513e9-8bb6-53a2-9707-b63a7192aaf7
-- title:
--   SF: sf top
-- statement:
--   The SF construction uses the sf top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/GaloisTheoremThirdForms.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/GaloisTheoremThirdForms.lean#L13-L13

import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF

theorem Formalism.RepresentationBoundsCohomology.SF.sf_top : GaloisTheoremPrimitiveData ∧ GaloisTheoremWithExtension := by sorry
