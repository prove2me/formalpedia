-- Prove2me | Theorems.hex_1a.hex_ad.Thm_Auto_integrable_bigU_mul_conj_bigU
-- name    : Auto.integrable_bigU_mul_conj_bigU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:52:14.844614+00:00
-- url     : https://prove2.me/theorems/1aad60d8-f80f-527b-a926-8e36d54e3d50
-- title:
--   Auto: integrable big U mul conj big U
-- statement:
--   The Auto construction uses the integrable big U mul conj big U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1691-L1705
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1691-L1705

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
open MeasureTheory
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]

theorem Auto.integrable_bigU_mul_conj_bigU {M : ℕ} {μ : Measure α} {f : Fin M → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (s s' : ℕ) :
    Integrable (fun x ↦ bigU f s x * conj (bigU f s' x)) μ := by sorry
