-- Prove2me | solution 1 for BandParity.distinct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T22:54:17.253861+00:00
-- url     : https://prove2.me/submissions/69e68089-edd6-4468-86d5-8cf480012c93

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_60.hex_c5.Def_BandParity_Basic
public import Theorems.hex_ce.hex_92.Thm_BandParity_gi_re
public import Theorems.hex_44.hex_56.Thm_BandParity_gi_im
attribute [local simp] BandParity.gi_re
attribute [local simp] BandParity.gi_im

set_option autoImplicit true
@[expose] public section
public section
open BandParity
namespace BandParity
theorem _root_.solution :
    ((1 : GaussianInt) = gi ↔ False) ∧ ((1 : GaussianInt) = -1 ↔ False) ∧
    ((1 : GaussianInt) = -gi ↔ False) ∧ (gi = 1 ↔ False) ∧ (gi = -1 ↔ False) ∧
    (gi = -gi ↔ False) ∧ ((-1 : GaussianInt) = 1 ↔ False) ∧ ((-1 : GaussianInt) = gi ↔ False) ∧
    ((-1 : GaussianInt) = -gi ↔ False) ∧ (-gi = 1 ↔ False) ∧ (-gi = gi ↔ False) ∧
    (-gi = (-1 : GaussianInt) ↔ False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [iff_false] <;> decide
end BandParity
