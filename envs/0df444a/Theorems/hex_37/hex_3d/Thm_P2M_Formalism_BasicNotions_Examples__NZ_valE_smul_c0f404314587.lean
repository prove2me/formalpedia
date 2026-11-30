-- Prove2me | Theorems.hex_37.hex_3d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_valE_smul_c0f404314587
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_valE_smul_c0f404314587
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:20:03.072958+00:00
-- url     : https://prove2.me/theorems/373de0b0-1c01-58cf-af65-b5f4ee5538b3
-- title:
--   P2 M Formalism Basic Notions Examples  NZ val E smul c0f404314587: P2 M Formalism Basic Notions Examples  NZ val E smul c0f404314587
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ val E smul c0f404314587 construction uses the P2 M Formalism Basic Notions Examples  NZ val E smul c0f404314587 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L77-L88

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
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
variable (v0 : Fin P.nV)
include v0

theorem P2M_Formalism_BasicNotions_Examples__NZ_valE_smul_c0f404314587 (γ : (levB P hp).Γ) (L : P.Tup) :
    valE P hp ((levB P hp).smul γ L) = ((levB P hp).χ γ : O) • (levB P hp).actX γ (valE P hp L) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«valE_smul» := P2M_Formalism_BasicNotions_Examples__NZ_valE_smul_c0f404314587
