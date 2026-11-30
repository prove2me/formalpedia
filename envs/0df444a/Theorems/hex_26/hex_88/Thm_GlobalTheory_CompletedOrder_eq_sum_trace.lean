-- Prove2me | Theorems.hex_26.hex_88.Thm_GlobalTheory_CompletedOrder_eq_sum_trace
-- name    : GlobalTheory.CompletedOrder.eq_sum_trace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:02.096141+00:00
-- url     : https://prove2.me/theorems/26881d16-00e8-5c67-8075-e08c7d9e9e9b
-- title:
--   Completed Order: eq sum trace
-- statement:
--   The Completed Order construction uses the eq sum trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegralClosureCompletedCMAlgebraCompactOpen.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegralClosureCompletedCMAlgebraCompactOpen.lean#L11-L32

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.CompletedOrder

theorem GlobalTheory.CompletedOrder.eq_sum_trace {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (R : Type) [CommRing R] [Algebra F R] (z : R ⊗[F] E) :
    z = ∑ i, Algebra.trace R (R ⊗[F] E) (z * (1 : R) ⊗ₜ[F] b i) • ((1 : R) ⊗ₜ[F] b.traceDual i) := by sorry
