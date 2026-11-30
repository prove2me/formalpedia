-- Prove2me | Theorems.hex_09.hex_f6.Thm_GlobalTheory_ClassFin_evC_eq_zero_of_mem_pts_of_stable
-- name    : GlobalTheory.ClassFin.evC_eq_zero_of_mem_pts_of_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:31:59.512723+00:00
-- url     : https://prove2.me/theorems/09f61ac9-8d68-4f45-895c-8912218ba939
-- title:
--   Class Fin: ev C eq zero of mem pts of stable
-- statement:
--   The Class Fin construction uses the ev C eq zero of mem pts of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EvalComplexPolyEqZeroOnRatZariskiClosure.lean#L71-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/EvalComplexPolyEqZeroOnRatZariskiClosure.lean#L71-L89

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRatPolysVanishingOfAutStableStatement
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
open Matrix
open scoped Kronecker ComplexOrder TensorProduct

theorem GlobalTheory.ClassFin.evC_eq_zero_of_mem_pts_of_stable : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) →
    ∀ f : MvPolynomial (ι × ι) ℂ, (∀ g ∈ Γ, _root_.GlobalTheory.ClassFin.evC f g = 0) →
    ∀ y ∈ _root_.GlobalTheory.ClassFin.pts Γ ℂ, _root_.GlobalTheory.ClassFin.evC f y = 0 := by sorry
