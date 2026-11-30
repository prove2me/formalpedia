-- Prove2me | Theorems.hex_42.hex_f0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_natAct_tor_ec765600073e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_natAct_tor_ec765600073e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:22.143954+00:00
-- url     : https://prove2.me/theorems/42f07d98-c0e2-5383-95df-c5be247732a9
-- title:
--   P2 M Formalism Basic Notions Examples  NZ nat Act tor ec765600073e: P2 M Formalism Basic Notions Examples  NZ nat Act tor ec765600073e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ nat Act tor ec765600073e construction uses the P2 M Formalism Basic Notions Examples  NZ nat Act tor ec765600073e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L67-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L67-L86

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)

theorem P2M_Formalism_BasicNotions_Examples__NZ_natAct_tor_ec765600073e (v0 a0) : ∃ c : Kf, IsZPow 2 c ∧ P.natAct (torM P v0 a0) = c • (P.subst (Gtor P v0 a0)).toLinearMap := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«natAct_tor» := P2M_Formalism_BasicNotions_Examples__NZ_natAct_tor_ec765600073e
