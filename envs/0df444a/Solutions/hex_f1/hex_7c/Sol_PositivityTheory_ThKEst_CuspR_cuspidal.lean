-- Prove2me | solution 1 for PositivityTheory.ThKEst.CuspR.cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:16.884318+00:00
-- url     : https://prove2.me/submissions/c7b99c57-7a55-4f18-a1dd-7b00690b71f5

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_6e.hex_91.Thm_PositivityTheory_ThKEst_CuspR_ratPts_eq
import Theorems.hex_13.hex_75.Thm_PositivityTheory_ThKEst_CuspR_unipRad_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdelicUnitaryGroups_ratPts_eq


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
theorem _root_.solution (f : GAd σ J → ℂ)
    (h5 : ∀ (r : ℕ) (C : Matrix (Fin n) (Fin r) E), 0 < r → LinearIndependent E Cᵀ → cT (σ : E →+* E) C * J * C = 0 →
      Van (rat (HR (AF F) σ J))
        (unip (HR (AF F) σ J) (Submodule.span E (Set.range Cᵀ)) fun z => (cT (σ : E →+* E) C * J) *ᵥ z = 0) f) :
    IsCuspidal σ J f := fun r C hC => by
  have := h5 r C hC.1 hC.2.1 hC.2.2
  rw [← unipRad_eq, ← ratPts_eq] at this
  exact this
end PositivityTheory.ThKEst.CuspR
