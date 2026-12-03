-- Prove2me | Theorems.hex_3f.hex_05.Thm_P2M_Formalism_BasicNotions_Examples__chv_singleton_4153c1769efc
-- name    : P2M_Formalism_BasicNotions_Examples__chv_singleton_4153c1769efc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:23.785457+00:00
-- url     : https://prove2.me/theorems/3f05e7ce-7a5c-5e23-8c46-16d1acb21c1f
-- title:
--   P2 M Formalism Basic Notions Examples  chv singleton 4153c1769efc: P2 M Formalism Basic Notions Examples  chv singleton 4153c1769efc
-- statement:
--   The P2 M Formalism Basic Notions Examples  chv singleton 4153c1769efc construction uses the P2 M Formalism Basic Notions Examples  chv singleton 4153c1769efc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L303-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L303-L307

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)
open Classical

theorem P2M_Formalism_BasicNotions_Examples__chv_singleton_4153c1769efc (c : ℂ) : chv {c} = c := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«chv_singleton» := P2M_Formalism_BasicNotions_Examples__chv_singleton_4153c1769efc
