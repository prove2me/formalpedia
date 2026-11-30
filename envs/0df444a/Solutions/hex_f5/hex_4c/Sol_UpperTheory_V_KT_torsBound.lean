-- Prove2me | solution 1 for UpperTheory.V.KT.torsBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:21:38.334581+00:00
-- url     : https://prove2.me/submissions/5742f8d2-449d-46f2-b650-875e0b60ffaf

import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
import Definitions.hex_7c.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ColsMinSmul
import Definitions.hex_c6.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ImportsAlt
import Definitions.hex_41.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Orbnum
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AcycSimp
import Definitions.hex_7e.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TupExact
import Definitions.hex_de.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsBoundOf
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_71.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Assembly
import Theorems.hex_75.hex_4c.Thm_UpperTheory_V_KT_tors_le
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d0.hex_40.Thm_UpperTheory_V_KH_torsBound_of
import Theorems.hex_04.hex_15.Thm_UpperTheory_V_KT_orbnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V
open UpperTheory UpperTheory.V UpperTheory.V.KT
namespace UpperTheory.V.KT
theorem _root_.solution : K.TorsBound (2 * 24 + 1) := by
  refine KH.torsBound_of 24 (by norm_num) fun L _ _ hL e he => ?_
  haveI := hL
  refine ⟨_, _, Nat.one_le_pow _ _ (by norm_num), ?_, ?_, tors_le L (4 * e + 4) (2 * e)⟩
  · have h := orbnum L (4 * e + 4) (2 * e) (by omega)
    have hn : 1 ≤ Module.finrank ℚ L := Module.finrank_pos
    have hD : 1 ≤ absD L := Int.natAbs_pos.2 (discr_ne_zero L)
    have hd : 1 ≤ dd L (4 * e + 4) := Nat.mul_pos hn (by omega)
    have hT : 1 ≤ 2 * absD L * dd L (4 * e + 4) := Nat.mul_pos (by omega) hd
    have h2 : orbBound L (4 * e + 4) (2 * e) ≤ (2 * absD L * dd L (4 * e + 4)) ^
        (24 * (2 * e) * dd L (4 * e + 4) ^ 3 * (4 * e + 4)) :=
      h.trans (Nat.pow_le_pow_right hT (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
    have hT' : (0 : ℝ) < ((2 * absD L * dd L (4 * e + 4) : ℕ) : ℝ) := by exact_mod_cast hT
    refine (Nat.cast_le.2 h2).trans (le_of_eq ?_)
    rw [Nat.cast_pow, ← Real.exp_log hT', ← Real.exp_nat_mul]
    unfold K.tBound
    congr 1
    simp only [dd, absD]
    push_cast
    ring
  · have hn : 1 ≤ Module.finrank ℚ L := Module.finrank_pos
    have h3 : (3 : ℝ) ≤ Real.exp 24 := by have := Real.add_one_le_exp (24 : ℝ); linarith
    have h1 : dd L (4 * e + 4) * (4 * e + 4) ≤ dd L (4 * e + 4) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    calc ((3 ^ (dd L (4 * e + 4) * (4 * e + 4)) : ℕ) : ℝ)
        ≤ ((3 ^ (dd L (4 * e + 4) ^ 2) : ℕ) : ℝ) :=
          Nat.cast_le.2 (Nat.pow_le_pow_right (by norm_num) h1)
      _ ≤ Real.exp 24 ^ (dd L (4 * e + 4) ^ 2) := by
          rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h3) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; simp only [dd]; push_cast; ring
end UpperTheory.V.KT
