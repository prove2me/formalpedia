-- Prove2me | Theorems.hex_25.hex_f0.Thm_Auto_integrable_conj_bigU_mul_bigU
-- name    : Auto.integrable_conj_bigU_mul_bigU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:46:11.874555+00:00
-- url     : https://prove2.me/theorems/25f09a9f-2804-5474-a95c-7fd05e0b1d3f
-- title:
--   Auto: integrable conj big U mul big U
-- statement:
--   The Auto construction uses the integrable conj big U mul big U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1262-L1276
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1262-L1276

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}

theorem Auto.integrable_conj_bigU_mul_bigU (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ) :
    MeasureTheory.Integrable (fun x ↦ conj (bigU f s x) * bigU f s x) μ := by sorry
