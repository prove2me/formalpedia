-- Prove2me | solution 1 for Nikodym.MultiQuad.dvd_nm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:28:38.862874+00:00
-- url     : https://prove2.me/submissions/0ad41049-8ed0-4fe9-bc27-d2060da80e51

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_one



set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (x : Order r) : x ∣ nm r x := by
  rw [nm, ← mul_prod_erase univ _ (mem_univ (1 : Fin m → ℤˣ)), conj_one, RingHom.id_apply]
  exact dvd_mul_right x _
end Nikodym.MultiQuad
