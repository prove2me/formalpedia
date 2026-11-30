-- Prove2me | solution 1 for PI.LevelKSplit.W.NCH.sHG_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:51:15.24367+00:00
-- url     : https://prove2.me/submissions/f1678b25-3525-47a5-8e23-66306f927c37

import Mathlib
import Definitions.hex_30.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_UnipotentRadicalActionFormula
import Definitions.hex_f9.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCDefs
import Definitions.hex_d4.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ToMatrixLin
import Definitions.hex_06.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_HeisenbergCocycleMemCentre
import Theorems.hex_85.hex_09.Thm_PI_LevelKSplit_W_NCH_mem_unipotent_radical_of
import Theorems.hex_b4.hex_9a.Thm_PI_LevelKSplit_W_NCH_lin_sHG
import Theorems.hex_0c.hex_7a.Thm_PI_LevelKSplit_W_NCH_sL_Xp
import Theorems.hex_4b.hex_5d.Thm_PI_LevelKSplit_W_NCH_sL_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCH
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
  PI.VolSemiDirect.W.PG.Dat
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
variable (hJ : IsHermND σ J) (H : (datR R σ J P T).Hyp) {half : R ⊗[F] E}
  (hh : Half (datR R σ J P T) half)
include hJ H hh
namespace PI.LevelKSplit.W.NCH
theorem _root_.solution {y : Fin r → Fin M → R ⊗[F] E} (hy : ∀ a, IsWp (datR R σ J P T) (y a)) :
    sHG hJ H hh hy ∈ PI.LevelKSplit.W.NC.LevelUnipotentSubgroup R σ J P := by
  refine mem_unipotent_radical_of (T := T) (fun a => ?_) (fun v hv => ?_)
  · rw [lin_sHG]
    exact sL_e H hy a
  · rw [lin_sHG, sL_Xp H hy hv, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
end PI.LevelKSplit.W.NCH
