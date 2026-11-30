-- Prove2me | Theorems.hex_42.hex_1a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_prodF_22f5f6844327
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_subst_prodF_22f5f6844327
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:51.688479+00:00
-- url     : https://prove2.me/theorems/421a3b99-81a5-525f-a950-37994cc25acc
-- title:
--   P2 M Formalism Basic Notions Examples  NZ subst prod F 22f5f6844327: P2 M Formalism Basic Notions Examples  NZ subst prod F 22f5f6844327
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ subst prod F 22f5f6844327 construction uses the P2 M Formalism Basic Notions Examples  NZ subst prod F 22f5f6844327 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevG.lean#L15-L27

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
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
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_subst_prodF_22f5f6844327 (G : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) Kf)
    (F : ∀ v, Fin (P.n' v) → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) Kf) :
    P.subst G (prodF P F) = prodF P fun v s => rowAct Kf (G v s) (F v s) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«subst_prodF» := P2M_Formalism_BasicNotions_Examples__NZ_subst_prodF_22f5f6844327
