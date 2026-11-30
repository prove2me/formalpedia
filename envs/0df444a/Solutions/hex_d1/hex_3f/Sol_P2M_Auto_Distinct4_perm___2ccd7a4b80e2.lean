-- Prove2me | solution 1 for P2M_Auto_Distinct4_perm___2ccd7a4b80e2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:33.675994+00:00
-- url     : https://prove2.me/submissions/5a540f77-8440-4659-9dd6-ccf6f6627d44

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
namespace Auto
namespace Distinct4
theorem _root_.solution {N : ℕ} {i j k l : Fin N} (h : Distinct4 i j k l) :
    Distinct4 i l k j := ⟨h.2.2.1, h.2.1, h.1, h.2.2.2.2.2.symm, h.2.2.2.2.1.symm,
      h.2.2.2.1.symm⟩
end Distinct4
end Auto
