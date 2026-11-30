-- Prove2me | Theorems.hex_10.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prodF_smul_b7fd91baf006
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_prodF_smul_b7fd91baf006
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:06:06.916227+00:00
-- url     : https://prove2.me/theorems/107d4198-570b-4e80-8ccf-d91b98d471d7
-- title:
--   P2 M Formalism Basic Notions Examples  NZ prod F smul b7fd91baf006: P2 M Formalism Basic Notions Examples  NZ prod F smul b7fd91baf006
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ prod F smul b7fd91baf006 construction uses the P2 M Formalism Basic Notions Examples  NZ prod F smul b7fd91baf006 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L146-L149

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_prodF_smul_b7fd91baf006 (c : ∀ v, Fin (P.n' v) → Kf) (F : ∀ v, Fin (P.n' v) → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) Kf) :
    prodF P (fun v s => c v s • F v s) = (∏ v, ∏ s, c v s) • prodF P F := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«prodF_smul» := P2M_Formalism_BasicNotions_Examples__NZ_prodF_smul_b7fd91baf006
