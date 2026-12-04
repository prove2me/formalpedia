-- Prove2me | solution 1 for P2M_GlobalTheory_PMon_FrameChange_cont__C_b18121afe5ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:42.441874+00:00
-- url     : https://prove2.me/submissions/3b0217cd-4f7b-4445-adad-aa1a7040a609

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
import Definitions.hex_3d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfFrobeniusIterateFixedFilZeroStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepOfFrobeniusFixedFrameChange
import Theorems.hex_85.hex_ae.Thm_GlobalTheory_PMon_FrameChange_cont_apply_Om
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_b0.hex_70.Thm_P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
import Theorems.hex_b2.hex_45.Thm_P2M_NormGaloisComplex_Bridge_RingBasics_norm__C_83b385740da8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FrameChange
open Topology Filter
namespace GlobalTheory.PMon.FrameChange
theorem _root_.solution {l : ℕ} [Fact l.Prime] (y : ℂ_[l]) : Continuous fun g : GQ l => Formalism.Per.σC g y := by
  refine continuous_iff_continuousAt.2 fun g₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨d, hd⟩ := (UniformSpace.Completion.denseRange_coe (α := Om l)).exists_dist_lt y
    (show (0 : ℝ) < ε / 3 by positivity)
  have h1 := Metric.tendsto_nhds.1 ((cont_apply_Om d).tendsto g₀) (ε / 3) (by positivity)
  filter_upwards [h1] with g hg
  have e : ∀ g' : GQ l, dist (Formalism.Per.σC g' y) (Formalism.Per.σC g' (d : ℂ_[l])) = dist y (d : ℂ_[l]) := fun g' => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, GlobalTheory.RingBasics.norm_σC]
  have e2 : dist (Formalism.Per.σC g (d : ℂ_[l])) (Formalism.Per.σC g₀ (d : ℂ_[l])) = dist (g d) (g₀ d) := by
    rw [GlobalTheory.RingBasics.σC_coe, GlobalTheory.RingBasics.σC_coe, UniformSpace.Completion.dist_eq]
  calc dist (Formalism.Per.σC g y) (Formalism.Per.σC g₀ y)
      ≤ dist (Formalism.Per.σC g y) (Formalism.Per.σC g (d : ℂ_[l])) + dist (Formalism.Per.σC g (d : ℂ_[l])) (Formalism.Per.σC g₀ (d : ℂ_[l])) +
        dist (Formalism.Per.σC g₀ (d : ℂ_[l])) (Formalism.Per.σC g₀ y) := dist_triangle4 _ _ _ _
    _ < ε := by rw [e, e2, dist_comm (Formalism.Per.σC g₀ _), e]; linarith
end GlobalTheory.PMon.FrameChange
