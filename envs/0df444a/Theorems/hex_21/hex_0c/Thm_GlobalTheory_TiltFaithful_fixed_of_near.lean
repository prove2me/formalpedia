-- Prove2me | Theorems.hex_21.hex_0c.Thm_GlobalTheory_TiltFaithful_fixed_of_near
-- name    : GlobalTheory.TiltFaithful.fixed_of_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:56:39.632142+00:00
-- url     : https://prove2.me/theorems/210c2a85-5ae8-47a8-82e6-183ada4c386a
-- title:
--   Tilt Faithful: fixed of near
-- statement:
--   The Tilt Faithful construction uses the fixed of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L178-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L178-L258

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TiltFaithful.fixed_of_near (hn : ∀ (g : GQ l) (x : Om l), ‖g x‖ = ‖x‖) (D A : Subgroup (GQ l))
    (hAD : A ≤ D) (S : Finset (GQ l)) (hS : Reps D A S) (a u : Om l) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (haD : ∀ d ∈ D, d a = a) (hu1 : ‖u‖ ≤ 1) (hu : ‖a‖ ≤ ‖∑ s ∈ S, s u‖)
    (hnear : ∀ y : Om l, ‖y‖ ≤ 1 → (∀ n ∈ A, n y = y) → ∀ d ∈ D,
      ‖d (u * y) - u * y‖ ≤ ‖a‖ ^ 3)
    (y : Om l) (hy : ∀ n ∈ A, n y = y) (g : GQ l) (hg : g ∈ D) : g y = y := by sorry
