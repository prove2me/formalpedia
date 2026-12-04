-- Prove2me | Theorems.hex_07.hex_31.Thm_P2M_Formalism_BasicNotions_Examples__absNorm_mod_fifteen_017dd9bd0d58
-- name    : P2M_Formalism_BasicNotions_Examples__absNorm_mod_fifteen_017dd9bd0d58
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:07.598961+00:00
-- url     : https://prove2.me/theorems/07313403-a3dd-5abf-8252-7e98b28389d3
-- title:
--   P2 M Formalism Basic Notions Examples  abs Norm mod fifteen 017dd9bd0d58: P2 M Formalism Basic Notions Examples  abs Norm mod fifteen 017dd9bd0d58
-- statement:
--   The P2 M Formalism Basic Notions Examples  abs Norm mod fifteen 017dd9bd0d58 construction uses the P2 M Formalism Basic Notions Examples  abs Norm mod fifteen 017dd9bd0d58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L11-L26

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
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
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB

theorem P2M_Formalism_BasicNotions_Examples__absNorm_mod_fifteen_017dd9bd0d58 (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) (h15 : p % 15 = 1)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ placesOver E p) : Ideal.absNorm v.asIdeal % 15 = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«absNorm_mod_fifteen» := P2M_Formalism_BasicNotions_Examples__absNorm_mod_fifteen_017dd9bd0d58
