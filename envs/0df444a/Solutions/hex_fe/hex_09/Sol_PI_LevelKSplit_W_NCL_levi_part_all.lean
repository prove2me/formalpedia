-- Prove2me | solution 1 for PI.LevelKSplit.W.NCL.levi_part_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:18:28.692527+00:00
-- url     : https://prove2.me/submissions/c46e8761-fd05-4c46-a7fd-31fd144f5b3d

import Mathlib
import Definitions.hex_e9.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_IsClosedAsub
import Definitions.hex_ef.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ContinuousLevLMat
import Definitions.hex_d8.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LeviPartAll
import Theorems.hex_fd.hex_7a.Thm_PI_LevelKSplit_W_NCL_Asub_le
import Theorems.hex_59.hex_29.Thm_PI_LevelKSplit_W_NCL_H_comm_A
import Theorems.hex_93.hex_b5.Thm_PI_LevelKSplit_W_NCL_continuous_levG
import Theorems.hex_ef.hex_e7.Thm_PI_LevelKSplit_W_NCL_isClosed_Asub
import Theorems.hex_07.hex_2e.Thm_PI_LevelKSplit_W_NCL_levG_inv_mul
import Theorems.hex_b2.hex_90.Thm_PI_LevelKSplit_W_NCL_levG_mem
import Theorems.hex_74.hex_90.Thm_PI_LevelKSplit_W_NCL_levi_inf_unipotent_eq_one
import Theorems.hex_58.hex_7c.Thm_PI_LevelKSplit_W_NCL_unipotent_radical_normal
import Theorems.hex_04.hex_c5.Thm_PI_LevelKSplit_W_SemiA_datR_hyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField PI.LevelKSplit.W.NC PI.VolSemiDirect.W
open scoped TensorProduct
namespace PI.LevelKSplit.W.NCL
theorem _root_.solution : LevPAll := by
  intro F E _ _ _ _ _ σ hσ M J _
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hσ.2.2.1]; norm_num)
  intro hJ hinv r P T hP
  have H : (datR (Af F) σ J P T).Hyp := datR_hyp hinv hJ hP
  exact ⟨Asub (Af F) σ J P, levG hinv hJ hP, Asub_le, isClosed_Asub hJ hinv P T hP,
    continuous_levG hinv hJ P T hP,
    fun n hn => ⟨levG_mem hinv hJ hP n, levG_inv_mul hinv hJ hP n hn⟩,
    fun u hu hu1 => levi_inf_unipotent_eq_one hinv hJ hP u hu hu1,
    fun n hn m hm => unipotent_radical_normal n m hn hm,
    fun h hh u hu => H_comm_A H h u hh hu⟩
end PI.LevelKSplit.W.NCL
