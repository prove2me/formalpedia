-- Prove2me | Theorems.hex_2f.hex_ca.Thm_GlobalTheory_Published_chebotarevOpenNormal_iff_cheb
-- name    : GlobalTheory.Published.chebotarevOpenNormal_iff_cheb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:38:01.953055+00:00
-- url     : https://prove2.me/theorems/2fcaefd1-4ea9-49ab-8efe-88e66a5a0ba5
-- title:
--   Published: chebotarev Open Normal iff cheb
-- statement:
--   The Published construction uses the chebotarev Open Normal iff cheb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ChebotarevOpenNormalIffDegreeOne.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ChebotarevOpenNormalIffDegreeOne.lean#L19-L19

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_73.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevOpenNormalIffDegreeOne_e5bb70bc307b329d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.chebotarevOpenNormal_iff_cheb : ChebotarevOpenNormal ↔ GlobalTheory.TwSys.Cheb := by sorry
