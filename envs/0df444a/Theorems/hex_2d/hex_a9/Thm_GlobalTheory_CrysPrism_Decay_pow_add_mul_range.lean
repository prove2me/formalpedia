-- Prove2me | Theorems.hex_2d.hex_a9.Thm_GlobalTheory_CrysPrism_Decay_pow_add_mul_range
-- name    : GlobalTheory.CrysPrism.Decay.pow_add_mul_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:28:23.35012+00:00
-- url     : https://prove2.me/theorems/2da9095f-c8d2-5cc3-bfdf-c77e4da731bc
-- title:
--   Decay: pow add mul range
-- statement:
--   The Decay construction uses the pow add mul range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPreservesLadicDecayDividedPower.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPreservesLadicDecayDividedPower.lean#L10-L23

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_26.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPreservesLadicDecayDividedPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.Decay

theorem GlobalTheory.CrysPrism.Decay.pow_add_mul_range {M R : Type} [AddCommGroup M] [CommRing R] (f : M →+ R)
    (hm : ∀ x y : M, ∃ z, f z = f x * f y) (x y : M) (c n : ℕ) :
    ∃ p g : M, f p = f x ^ (n + 1) ∧ (f x + c * f y) ^ (n + 1) = f x ^ (n + 1) + c * f g := by sorry
