-- Prove2me | Theorems.hex_20.hex_be.Thm_GlobalTheory_CrysPrism_DpGood_mono_mem
-- name    : GlobalTheory.CrysPrism.DpGood.mono_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:01.896367+00:00
-- url     : https://prove2.me/theorems/20bed487-5d02-5312-b2da-c2e40204feae
-- title:
--   Dp Good: mono mem
-- statement:
--   The Dp Good construction uses the mono mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedPowerMonomialFrobeniusCongrPow.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedPowerMonomialFrobeniusCongrPow.lean#L74-L85

import Mathlib
import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerMonomialFrobeniusCongrPow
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
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.DpGood
variable {l : ℕ} [Fact l.Prime] {a : ℕ} [NeZero a] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (t : Wq l a →ₐ[ℤ_[l]] O) (e : ℕ)

theorem GlobalTheory.CrysPrism.DpGood.mono_mem (N : ℕ) (c : K) (k : ℕ) (h : ((N / e).factorial : K) * c = k) :
    (fun _ => monomial N c : ZMod a → K⟦X⟧) ∈ SdSet t K e := by sorry
