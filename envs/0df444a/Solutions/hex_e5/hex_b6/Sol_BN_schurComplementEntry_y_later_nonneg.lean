-- Prove2me | solution 1 for BN.schurComplementEntry_y_later_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:03:02.842899+00:00
-- url     : https://prove2.me/submissions/9554ef9e-8bb7-4f49-a48d-aad41717ad70

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_90.hex_0e.Thm_BN_schurComplementEntry_eq_minor_div_det
import Theorems.hex_40.hex_53.Thm_BN_MX_zBlock_leading_det_pos
import Theorems.hex_38.hex_d8.Thm_BN_idxZ_inj
import Theorems.hex_6a.hex_ed.Thm_BN_elimSnoc_eq_finSnoc
import Theorems.hex_39.hex_78.Thm_BN_castLE_lt
import Theorems.hex_19.hex_f1.Thm_BN_elimRowY_eq_snoc
import Theorems.hex_41.hex_c1.Thm_BN_det_MX_snoc_y_nonneg
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_5e.hex_3a.Thm_BN_idxZ_ne_idxY
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    {m : ℕ} (hm : m ≤ k) {j : Fin k} (hj : m ≤ j.val) (ℓ : Fin p) :
    0 ≤ schurComplementEntry (M (Xconfig s t ρ x))
      (idxZ (p := p) ∘ Fin.castLE hm) (idxY ℓ) (idxZ j) := by
  have he : StrictMono (Fin.castLE hm) := Fin.strictMono_castLE hm
  have hZinj : (idxZ (p := p) : Fin k → ConfigIdx k p).Injective :=
    fun _ _ h ↦ (idxZ_inj (p := p)).mp h
  have heZ : (idxZ (p := p) ∘ Fin.castLE hm).Injective :=
    hZinj.comp (Fin.castLE_injective hm)
  have hjn : j ∉ Set.range (Fin.castLE hm) := by
    rintro ⟨i, hi⟩
    exact (i.isLt.trans_le hj).ne (by simpa [Fin.ext_iff] using hi)
  have hjnZ : idxZ (p := p) j ∉ Set.range (idxZ (p := p) ∘ Fin.castLE hm) := by
    rintro ⟨i, hi⟩
    exact hjn ⟨i, (idxZ_inj (p := p)).mp hi⟩
  have hYn : idxY (k := k) ℓ ∉ Set.range (idxZ (p := p) ∘ Fin.castLE hm) := by
    rintro ⟨i, hi⟩
    exact (idxZ_ne_idxY (p := p) (Fin.castLE hm i) ℓ) hi
  have hdet := MX_zBlock_leading_det_pos s t ρ x hs ht hρ hm
  have hdet' :
      ((M (Xconfig s t ρ x)).submatrix
          (idxZ (p := p) ∘ Fin.castLE hm) (idxZ (p := p) ∘ Fin.castLE hm)).det ≠ 0 := by
    simpa [submatrix_submatrix] using hdet.ne'
  have hnum := det_MX_snoc_y_nonneg s t ρ x hs ht hmono hρ hx he (ℓ := ℓ) hjn
    (fun i ↦ (castLE_lt hm hj i).le)
  rw [schurComplementEntry_eq_minor_div_det (M (Xconfig s t ρ x))
      (idxZ (p := p) ∘ Fin.castLE hm) heZ hYn hjnZ hdet']
  refine div_nonneg ?_ hdet.le
  simpa [elimRowY_eq_snoc, elimSnoc_eq_finSnoc, Function.comp_assoc,
    submatrix_submatrix, Fin.comp_snoc] using hnum
end BN
