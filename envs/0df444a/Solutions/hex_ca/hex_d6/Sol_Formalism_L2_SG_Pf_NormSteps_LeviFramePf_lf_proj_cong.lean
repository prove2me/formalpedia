-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_proj_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:44.829097+00:00
-- url     : https://prove2.me/submissions/074b7224-4aa9-4d3b-a9fb-09fad64832c0

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_0e.hex_8b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_memL_smul
import Theorems.hex_14.hex_66.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_eps_vec_cong
import Theorems.hex_81.hex_28.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_cf_eq
import Theorems.hex_66.hex_0b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_term_eq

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
theorem _root_.solution (g : ℕ) (hεε : ε * ε = ε) (hσε : sigA I ε = ε) (h1ε : ZMod' I g (1 - ε))
    (hu : ∀ k, ε • uR k ∈ I.Lf) (hQ : ∀ k l, Q k l ∈ IntAf I.F I.E) {y : VA I} (hy : y ∈ I.Lf)
    (hZ : ∀ l, ZMod' I g (hA I (ε • uR l) y)) : lfProj I ε uR Q y - y ∈ mL I g := by
  choose t ht he using hZ
  have hc : ∀ k, ZMod' I g (lfCf I ε uR Q y k) := fun k => by
    refine ⟨∑ l, Q k l * t l, sum_mem fun l _ => mul_mem (hQ k l) (ht l), ?_⟩
    rw [lf_cf_eq I ε uR Q hσε y k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [he l]
    ring
  have hsum : ∑ k, lfCf I ε uR Q y k • uR k ∈ mL I g := by
    refine (mL I g).sum_mem fun k _ => ?_
    obtain ⟨s, hs, hse⟩ := hc k
    rw [lf_term_eq I ε uR Q hεε y k, hse, ← smul_smul]
    unfold mL
    exact Submodule.subset_span ⟨s • (ε • uR k), lf_memL_smul I hs (hu k), rfl⟩
  have h1 := lf_eps_vec_cong h1ε hy
  unfold lfProj
  rw [show ε • y - ∑ k, lfCf I ε uR Q y k • uR k - y = (ε • y - y) - ∑ k, lfCf I ε uR Q y k • uR k by abel]
  exact (mL I g).sub_mem h1 hsum
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
