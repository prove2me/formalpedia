-- Prove2me | Theorems.hex_09.hex_be.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eq_of_dom_c9dab0532e12
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eq_of_dom_c9dab0532e12
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:47.727133+00:00
-- url     : https://prove2.me/theorems/09be4406-30ad-56ca-aea2-6d3fcffda954
-- title:
--   P2 M Formalism Basic Notions Examples  NZ eq of dom c9dab0532e12: P2 M Formalism Basic Notions Examples  NZ eq of dom c9dab0532e12
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ eq of dom c9dab0532e12 construction uses the P2 M Formalism Basic Notions Examples  NZ eq of dom c9dab0532e12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L85-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L85-L107

import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_eq_of_dom_c9dab0532e12 {S : Type*} [Fintype S] {k : ℕ} (μ ν : S → Fin k → ℕ)
    (hdom : ∀ s (c : ℕ), (∑ a : Fin k with a.val < c, μ s a) ≤ ∑ a : Fin k with a.val < c, ν s a)
    (hsum : ∀ a, ∑ s, μ s a = ∑ s, ν s a) : μ = ν := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eq_of_dom» := P2M_Formalism_BasicNotions_Examples__NZ_eq_of_dom_c9dab0532e12
