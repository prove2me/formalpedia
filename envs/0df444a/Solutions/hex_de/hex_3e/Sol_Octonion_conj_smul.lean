-- Prove2me | solution 1 for Octonion.conj_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:36:47.062967+00:00
-- url     : https://prove2.me/submissions/02b10a3c-554f-4adf-90c8-30abdcb45a77

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
import Theorems.hex_dc.hex_b6.Thm_Octonion_conj_zero
import Theorems.hex_3f.hex_3c.Thm_Octonion_conj_add
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_03.hex_38.Thm_Octonion_re_conj
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
attribute [local ext] Octonion.ext
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.re_conj
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords


attribute [local simp] Octonion.conj_zero
attribute [local simp] Octonion.conj_add

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (r : ℝ) (x : Octonion) : conj (r • x) = r • conj x := by
  ext i; simp only [conj, smul_coords]; split_ifs <;> ring
end Octonion
