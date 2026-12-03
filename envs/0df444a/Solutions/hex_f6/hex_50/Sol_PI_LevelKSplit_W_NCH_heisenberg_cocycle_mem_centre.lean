-- Prove2me | solution 1 for PI.LevelKSplit.W.NCH.heisenberg_cocycle_mem_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:17:27.985158+00:00
-- url     : https://prove2.me/submissions/be7bf46d-b839-4e4c-95e4-c9d9c3cd4a74

import Mathlib
import Definitions.hex_30.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_UnipotentRadicalActionFormula
import Definitions.hex_f9.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCDefs
import Definitions.hex_d4.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ToMatrixLin
import Definitions.hex_06.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_HeisenbergCocycleMemCentre
import Theorems.hex_b4.hex_9a.Thm_PI_LevelKSplit_W_NCH_lin_sHG
import Theorems.hex_ed.hex_bd.Thm_PI_LevelKSplit_W_NCH_sHG_mem
import Theorems.hex_d6.hex_86.Thm_PI_LevelKSplit_W_NCH_N_xp
import Theorems.hex_0c.hex_7a.Thm_PI_LevelKSplit_W_NCH_sL_Xp
import Theorems.hex_bb.hex_7a.Thm_PI_LevelKSplit_W_NCH_sL_span
import Theorems.hex_4c.hex_34.Thm_PI_LevelKSplit_W_SemiG_Dat_h_add_left
import Theorems.hex_ae.hex_61.Thm_PI_VolSemiDirect_W_PG_Dat_h_add_left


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
theorem _root_.solution {y y' : Fin r → Fin M → R ⊗[F] E} (hy : ∀ a, IsWp (datR R σ J P T) (y a))
    (hy' : ∀ a, IsWp (datR R σ J P T) (y' a)) (hyy : ∀ a, IsWp (datR R σ J P T) ((y + y') a)) :
    sHG hJ H hh hy * sHG hJ H hh hy' * (sHG hJ H hh hyy)⁻¹ ∈ PI.LevelKSplit.W.NC.Zsub R σ J P := by
  refine ⟨(Nsub R σ J P).mul_mem ((Nsub R σ J P).mul_mem (sHG_mem hJ H hh hy).1
    (sHG_mem hJ H hh hy').1) ((Nsub R σ J P).inv_mem (sHG_mem hJ H hh hyy).1), fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, Xp (datR R σ J P T) u ∧ lin R σ J (sHG hJ H hh hyy) u = v :=
    ⟨lin R σ J (sHG hJ H hh hyy)⁻¹ v,
      N_xp hJ H hh ((Nsub R σ J P).inv_mem (sHG_mem hJ H hh hyy).1) hv, lin_lin_inv R σ J _ _⟩
  rw [lin_mul, lin_inv_lin, lin_mul]
  simp only [lin_sHG]
  have hs : ∑ b, (datR R σ J P T).h (y' b) u • (datR R σ J P T).e b ∈
      Submodule.span (R ⊗[F] E) (Set.range (datR R σ J P T).e) :=
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  rw [sL_Xp H hy' hu, map_sub, sL_Xp H hy hu, sL_span H hy hs, sL_Xp H hyy hu]
  simp only [Pi.add_apply, h_add_left, add_smul, Finset.sum_add_distrib]
  abel
end PI.LevelKSplit.W.NCH
