-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_proj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:47.810146+00:00
-- url     : https://prove2.me/submissions/e3b9b2d3-aac3-4118-8de8-0b865449f948

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_0e.hex_8b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_memL_smul
import Theorems.hex_81.hex_28.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_cf_eq
import Theorems.hex_66.hex_0b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_term_eq
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) {ι : Type} [Fintype ι] [DecidableEq ι] (ε : I.E ⊗[I.F] Af I.F) (uR : ι → VA I)
  (Q : Matrix ι ι (I.E ⊗[I.F] Af I.F))
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution (hεO : ε ∈ IntAf I.F I.E) (hεε : ε * ε = ε) (hσε : sigA I ε = ε)
    (hu : ∀ k, ε • uR k ∈ I.Lf) (hQ : ∀ k l, Q k l ∈ IntAf I.F I.E) {y : VA I} (hy : y ∈ I.Lf) :
    lfProj I ε uR Q y ∈ I.Lf := by
  have hc : ∀ k, lfCf I ε uR Q y k ∈ IntAf I.F I.E := fun k => by
    rw [lf_cf_eq I ε uR Q hσε y k]
    exact sum_mem fun l _ => mul_mem (hQ k l) (hA_int (hu := hu l) (hv := hy))
  unfold lfProj
  refine I.Lf.sub_mem (lf_memL_smul I hεO hy) (I.Lf.sum_mem fun k _ => ?_)
  rw [lf_term_eq I ε uR Q hεε y k]
  exact lf_memL_smul I (hc k) (hu k)
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
