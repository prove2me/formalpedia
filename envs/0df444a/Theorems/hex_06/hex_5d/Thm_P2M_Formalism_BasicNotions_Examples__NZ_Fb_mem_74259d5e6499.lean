-- Prove2me | Theorems.hex_06.hex_5d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Fb_mem_74259d5e6499
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_Fb_mem_74259d5e6499
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:29:43.247959+00:00
-- url     : https://prove2.me/theorems/065d10c6-b6b2-5112-8e2f-dea6db8b5a1b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Fb mem 74259d5e6499: P2 M Formalism Basic Notions Examples  NZ Fb mem 74259d5e6499
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Fb mem 74259d5e6499 construction uses the P2 M Formalism Basic Notions Examples  NZ Fb mem 74259d5e6499 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevK.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevK.lean#L28-L41

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
variable (v0 : Fin P.nV)
include v0

theorem P2M_Formalism_BasicNotions_Examples__NZ_Fb_mem_74259d5e6499 (c : C) : Fb P hp C c ∈ (gatC P hp C).M := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«Fb_mem» := P2M_Formalism_BasicNotions_Examples__NZ_Fb_mem_74259d5e6499
