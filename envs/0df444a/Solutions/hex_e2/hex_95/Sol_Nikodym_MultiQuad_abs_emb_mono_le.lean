-- Prove2me | solution 1 for Nikodym.MultiQuad.abs_emb_mono_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:43:45.936259+00:00
-- url     : https://prove2.me/submissions/4d7e1d96-a2b8-434b-a9eb-d27c11579980

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_d3.hex_2b.Thm_Nikodym_MultiQuad_sqrt_prod_le_prod
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_a4.hex_ad.Thm_Nikodym_MultiQuad_emb_mono
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.abs_sgn

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (ε : Fin m → ℤˣ) (T : Finset (Fin m)) :
    |emb r ε (mono r T)| ≤ ∏ j, (r j : ℝ) := by
  rw [emb_mono, abs_mul, ← Int.cast_abs, abs_sgn, Int.cast_one, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_prod_le_prod hr1 T
end Nikodym.MultiQuad
