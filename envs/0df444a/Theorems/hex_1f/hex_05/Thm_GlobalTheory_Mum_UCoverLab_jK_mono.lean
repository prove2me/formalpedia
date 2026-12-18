-- Prove2me | Theorems.hex_1f.hex_05.Thm_GlobalTheory_Mum_UCoverLab_jK_mono
-- name    : GlobalTheory.Mum.UCoverLab.jK_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T03:41:11.109105+00:00
-- url     : https://prove2.me/theorems/1f05743b-e10f-5afc-b45f-3ded9fd99bb9
-- title:
--   UCover Lab: j K mono
-- statement:
--   The UCover Lab construction uses the j K mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLabelledCoverOfOddPrime.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLabelledCoverOfOddPrime.lean#L18-L21

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RecognitionDegDataLabelsAtEveryTraitStatement
import Definitions.hex_80.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfLabelledCover
import Definitions.hex_ea.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralImageOfField
import Definitions.hex_f2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorFieldPointThroughGenericPointStatement
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLabelledCoverOfOddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UCoverLab

theorem GlobalTheory.Mum.UCoverLab.jK_mono (R : Type) [CommRing R] [IsDomain R] : Mono (jK R) := by sorry
