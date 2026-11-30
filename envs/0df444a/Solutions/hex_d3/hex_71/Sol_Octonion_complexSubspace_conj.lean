-- Prove2me | solution 1 for Octonion.complexSubspace_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:42:39.03954+00:00
-- url     : https://prove2.me/submissions/3d53dda4-f9ee-48ad-a7c1-2ff9775f950d

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
attribute [local ext] Octonion.ext
attribute [local simp] Octonion.zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.neg_coords

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (J : ComplexStructure) (a : Octonion)
    (ha : a ∈ complexSubspace J) :
    conj a ∈ complexSubspace J := by
  obtain ⟨r, s, rfl⟩ := ha
  have hu0 : J.u.coords 0 = 0 := J.is_unit_imag.1
  exact ⟨r, -s, by
    ext i; simp only [conj, add_coords, smul_coords, one, hu0]
    split_ifs with h <;> first | (subst h; simp [hu0]) | ring⟩
end Octonion
