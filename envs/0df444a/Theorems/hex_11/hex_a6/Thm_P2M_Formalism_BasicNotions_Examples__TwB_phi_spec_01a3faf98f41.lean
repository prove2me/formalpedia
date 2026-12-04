-- Prove2me | Theorems.hex_11.hex_a6.Thm_P2M_Formalism_BasicNotions_Examples__TwB_phi_spec_01a3faf98f41
-- name    : P2M_Formalism_BasicNotions_Examples__TwB_phi_spec_01a3faf98f41
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:12.328586+00:00
-- url     : https://prove2.me/theorems/11a6ff00-3d37-5407-ac89-5df961093800
-- title:
--   P2 M Formalism Basic Notions Examples  Tw B phi spec 01a3faf98f41: P2 M Formalism Basic Notions Examples  Tw B phi spec 01a3faf98f41
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw B phi spec 01a3faf98f41 construction uses the P2 M Formalism Basic Notions Examples  Tw B phi spec 01a3faf98f41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L41-L42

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
open Formalism.BasicNotions.Examples₂.TwB
variable (F : Type) [Field F] [NumberField F]

theorem P2M_Formalism_BasicNotions_Examples__TwB_phi_spec_01a3faf98f41 (i : TwT F) (x : 𝓞 F) : x ∈ i.2.1.asIdeal ↔ ‖phi F i (x : F)‖ < 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwB».«phi_spec» := P2M_Formalism_BasicNotions_Examples__TwB_phi_spec_01a3faf98f41
