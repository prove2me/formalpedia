-- Prove2me | solution 1 for Formalism.L2.Col.nz_minor_swap_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:35:33.446552+00:00
-- url     : https://prove2.me/submissions/79931947-820d-420e-ad37-0d57210f28f2

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_7e.hex_52.Thm_Formalism_L2_Col_nz_rowAct_minor
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a b : Fin n} (hab : a < b) (i : ℕ) (hi : i ≤ n) (hb : b.val < i) :
    rowAct K (n := n) (pM K (Equiv.swap a b))ᵀ (lpMinor K i hi hi) = -lpMinor K i hi hi := by
  rw [nz_rowAct_minor]
  have ha : a.val < i := lt_trans hab hb
  have hne : (⟨a.val, ha⟩ : Fin i) ≠ ⟨b.val, hb⟩ := fun h => (ne_of_lt hab) (Fin.ext (Fin.mk.inj_iff.mp h))
  have h1 : (Matrix.of fun p q : Fin i => (X (Equiv.swap a b (Fin.castLE hi p), Fin.castLE hi q) : MvPolynomial (Fin n × Fin n) K)) =
      (Matrix.of fun p q : Fin i => (X (Fin.castLE hi p, Fin.castLE hi q) : MvPolynomial (Fin n × Fin n) K)).submatrix
        (Equiv.swap (⟨a.val, ha⟩ : Fin i) ⟨b.val, hb⟩) id := by
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
    have key : Equiv.swap a b (Fin.castLE hi p) = Fin.castLE hi (Equiv.swap (⟨a.val, ha⟩ : Fin i) ⟨b.val, hb⟩ p) := by
      by_cases hpa : p = ⟨a.val, ha⟩
      · subst hpa
        rw [Equiv.swap_apply_left]
        have : Fin.castLE hi ⟨a.val, ha⟩ = a := Fin.ext rfl
        rw [this, Equiv.swap_apply_left]
        exact Fin.ext rfl
      · by_cases hpb : p = ⟨b.val, hb⟩
        · subst hpb
          rw [Equiv.swap_apply_right]
          have : Fin.castLE hi ⟨b.val, hb⟩ = b := Fin.ext rfl
          rw [this, Equiv.swap_apply_right]
          exact Fin.ext rfl
        · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_of_ne_of_ne]
          · intro h
            exact hpa (Fin.ext (show p.val = a.val from congrArg Fin.val h))
          · intro h
            exact hpb (Fin.ext (show p.val = b.val from congrArg Fin.val h))
    rw [key]
  rw [h1, Matrix.det_permute, Equiv.Perm.sign_swap hne]
  unfold lpMinor
  simp
end Formalism.L2.Col
