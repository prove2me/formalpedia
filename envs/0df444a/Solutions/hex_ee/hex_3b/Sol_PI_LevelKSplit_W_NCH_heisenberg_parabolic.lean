-- Prove2me | solution 1 for PI.LevelKSplit.W.NCH.heisenberg_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:41.303338+00:00
-- url     : https://prove2.me/submissions/dd0da175-54a5-4bbb-a766-80998cfef329

import Mathlib
import Definitions.hex_06.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_HeisenbergCocycleMemCentre
import Definitions.hex_4f.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCHeisC
import Definitions.hex_fa.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCIface
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_b0.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_HeisenbergParabolicAll
import Theorems.hex_45.hex_15.Thm_PI_LevelKSplit_W_NCH_H_comm_Z
import Theorems.hex_8b.hex_89.Thm_PI_LevelKSplit_W_NCH_H_conj_sHG
import Theorems.hex_7a.hex_a0.Thm_PI_LevelKSplit_W_NCH_H_isWp
import Theorems.hex_c5.hex_0c.Thm_PI_LevelKSplit_W_NCH_N_norm_Z
import Theorems.hex_69.hex_f4.Thm_PI_LevelKSplit_W_NCH_Z_comm
import Theorems.hex_1a.hex_9b.Thm_PI_LevelKSplit_W_NCH_centre_le_unipotent_radical
import Theorems.hex_2a.hex_45.Thm_PI_LevelKSplit_W_NCH_continuous_sLmat
import Theorems.hex_c7.hex_fd.Thm_PI_LevelKSplit_W_NCH_continuous_yH
import Theorems.hex_f6.hex_50.Thm_PI_LevelKSplit_W_NCH_heisenberg_cocycle_mem_centre
import Theorems.hex_25.hex_9b.Thm_PI_LevelKSplit_W_NCH_inv_mul_mem_Z
import Theorems.hex_ed.hex_bd.Thm_PI_LevelKSplit_W_NCH_sHG_mem
import Theorems.hex_90.hex_6b.Thm_PI_LevelKSplit_W_NCH_yH_mul_Z
import Theorems.hex_34.hex_2d.Thm_PI_LevelKSplit_W_NCH_yH_sHG
import Theorems.hex_04.hex_c5.Thm_PI_LevelKSplit_W_SemiA_datR_hyp
import Theorems.hex_fa.hex_bd.Thm_PI_VolSemiDirect_W_Md_continuous_into_HA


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub PI.VolSemiDirect.W NumberField IsDedekindDomain
open scoped TensorProduct
namespace PI.LevelKSplit.W.NCH
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) :
    PI.LevelKSplit.W.NC.HeisP F E σ M J := by
  intro hJ hσσ r P T hP
  have H : (datR (Af F) σ J P T).Hyp := datR_hyp (R := Af F) hσσ hJ hP
  have hh : Half (datR (Af F) σ J P T) (algebraMap F (Af F ⊗[F] E) (1 / 2)) := by
    refine ⟨?_, ?_⟩
    · rw [← map_add, add_halves, map_one]
    · show (Algebra.TensorProduct.map (AlgHom.id F (Af F)) σ) (algebraMap F (Af F ⊗[F] E) (1 / 2)) =
        algebraMap F (Af F ⊗[F] E) (1 / 2)
      exact AlgHom.commutes _ _
  have hcy : Continuous fun y : Fin r → PI.LevelKSplit.W.NC.Wp (Af F) σ J P =>
      fun a => (y a : Fin M → Af F ⊗[F] E) :=
    continuous_pi fun a => continuous_subtype_val.comp (continuous_apply a)
  refine ⟨fun y => sHG hJ H hh (y := fun a => (y a : Fin M → Af F ⊗[F] E)) (fun a => (y a).2),
    ?_, continuous_yH P, fun y => sHG_mem hJ H hh _, fun g hg => ?_, fun y z hz a => ?_,
    centre_le_unipotent_radical hJ H hh, fun z hz g hg => Z_comm hJ H hh hz hg, fun y y' => ?_,
    fun g hg z hz => N_norm_Z hJ H hh hg hz, fun g hg y => ?_, fun g hg z hz => H_comm_Z hJ H hh hg hz⟩
  · exact Md.continuous_into_HA hJ (continuous_sLmat P T _ hcy)
  · exact ⟨fun a => ⟨_, isWp_yH hJ H hh g a⟩, fun a => rfl, inv_mul_mem_Z hJ H hh hg⟩
  · exact (yH_mul_Z hJ H hh (sHG_mem hJ H hh _) hz a).trans (yH_sHG hJ H hh _ a)
  · exact heisenberg_cocycle_mem_centre hJ H hh (y := fun a => (y a : Fin M → Af F ⊗[F] E))
      (y' := fun a => (y' a : Fin M → Af F ⊗[F] E)) (fun a => (y a).2) (fun a => (y' a).2)
      (fun a => ((y + y') a).2)
  · exact ⟨fun a => ⟨lin (Af F) σ J g (y a), H_isWp hJ H hh hg (y a).2⟩, fun a => rfl,
      H_conj_sHG hJ H hh hg _ _⟩
end PI.LevelKSplit.W.NCH
