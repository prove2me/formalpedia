-- Prove2me | solution 1 for PositivityTheory.ThKEst.CuspR.rapidG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:07:03.101952+00:00
-- url     : https://prove2.me/submissions/56d7723d-f570-44db-af5e-86eb98329acd

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_32.hex_bf.Thm_GlobalTheory_SiegelSet_exists_cover
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
open PositivityTheory.ThKEst.CuspR
open LatticeQuotientMeasure
namespace PositivityTheory.ThKEst.CuspR
theorem _root_.solution (hS : GlobalTheory.Published.SiegelSetUnitary) (h : IsCMExt F E σ) (hJ : IsHermND σ J) (f : GAd σ J → ℂ)
    (hm : IsSmoothModerate σ J f) (hc : IsCuspidal σ J f) (N : ℕ) :
    ∃ C : ℝ, ∀ g, ∃ γ ∈ ratPts σ J, ‖f g‖ * (height σ J (γ * g) : ℝ) ^ N ≤ C := by
  obtain ⟨S₀, -, hcov, -, -, hφ⟩ := exists_cover hS h hJ
  obtain ⟨C, hC⟩ := (hφ f hm hc N).1
  refine ⟨C, fun g => ?_⟩
  obtain ⟨γ, hγ, s, hs, rfl⟩ := hcov g
  refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
  rw [inv_mul_cancel_left, hm.left γ hγ]
  exact hC s hs
end PositivityTheory.ThKEst.CuspR
