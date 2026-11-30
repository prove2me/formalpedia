-- Prove2me | solution 1 for Octonion.complexSubspace_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:42:07.852871+00:00
-- url     : https://prove2.me/submissions/d4eca3ef-331b-4d83-b901-e0eb79a93c83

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
theorem _root_.solution (J : ComplexStructure) (r : ℝ) (a : Octonion)
    (ha : a ∈ complexSubspace J) :
    r • a ∈ complexSubspace J := by
  obtain ⟨r₁, s₁, rfl⟩ := ha
  exact ⟨r * r₁, r * s₁, by ext i; simp only [add_coords, smul_coords, one]; ring⟩
end Octonion
