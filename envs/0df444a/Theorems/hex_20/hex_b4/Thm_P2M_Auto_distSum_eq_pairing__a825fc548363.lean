-- Prove2me | Theorems.hex_20.hex_b4.Thm_P2M_Auto_distSum_eq_pairing__a825fc548363
-- name    : P2M_Auto_distSum_eq_pairing__a825fc548363
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:23:58.121322+00:00
-- url     : https://prove2.me/theorems/20b48a68-4a14-5ef1-a1b5-ac4023e6e06b
-- title:
--   P2 M Auto dist Sum eq pairing  a825fc548363: P2 M Auto dist Sum eq pairing  a825fc548363
-- statement:
--   Reindexing turns the distinct-quadruple sum into the second pairing.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L806-L817
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L806-L817

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem P2M_Auto_distSum_eq_pairing__a825fc548363 {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    distSum f x = ∑ i, ∑ j, ∑ k, ∑ l,
      if Distinct4 i j k l then symForm f i k x * symForm f j l x else 0 := by sorry

alias «Auto».«distSum_eq_pairing₂» := P2M_Auto_distSum_eq_pairing__a825fc548363
