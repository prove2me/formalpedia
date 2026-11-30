-- Prove2me | solution 1 for Nikodym.MultiQuad.nm_eq_normInt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:55:16.602256+00:00
-- url     : https://prove2.me/submissions/f61bbcbb-242e-4c00-a71e-be149f11588a

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Theorems.hex_3a.hex_99.Thm_Nikodym_MultiQuad_conj_nm
import Theorems.hex_ea.hex_7d.Thm_Nikodym_MultiQuad_repr_eq_zero_of_conj_eq
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_03.hex_bb.Thm_Nikodym_MultiQuad_monoBasis_repr_sum
import Theorems.hex_21.hex_cd.Thm_Nikodym_MultiQuad_reduce_gen
import Theorems.hex_7e.hex_9f.Thm_Nikodym_MultiQuad_reduce_intCast
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
attribute [local simp] Nikodym.MultiQuad.abs_sgn
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one
attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.reduce_gen
attribute [local simp] Nikodym.MultiQuad.reduce_intCast
attribute [local simp] Nikodym.MultiQuad.sgn_empty



set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    nm r x = (normInt hr1 hsq hcop x : Order r) := by
  have h := monoBasis_repr_sum hr1 hsq hcop (nm r x)
  rw [← h, sum_eq_single ∅ (fun S _ hS ↦ ?_) fun h ↦ absurd (mem_univ _) h]
  · simp [normInt]
  · rw [repr_eq_zero_of_conj_eq hr1 hsq hcop (fun δ ↦ conj_nm r δ x) hS]
    simp
end Nikodym.MultiQuad
