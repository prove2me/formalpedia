-- Prove2me | solution 1 for GlobalTheory.CovTop.VolUp.OneMeasure.exists_of_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:50:11.618977+00:00
-- url     : https://prove2.me/submissions/cf334c8f-9fd4-4a26-9288-c2e0c0269150

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_ac.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOne
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULe
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_97.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureDetOneFactorNearIdentityLe
import Theorems.hex_ca.hex_93.Thm_GlobalTheory_CovTop_VolUp_OneMeasure_dg_unitary
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_a4.hex_49.Thm_GlobalTheory_UpqTopology_range_mat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.OneMeasure
open Filter Topology
namespace GlobalTheory.CovTop.VolUp.OneMeasure
theorem _root_.solution {p q : ℕ} (a₀ : Fin p ⊕ Fin q) {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ d : UpqT p q, UpqT.mat d = dg a₀ c := by
  have h : dg a₀ c ∈ Set.range (UpqT.mat (P := p) (Q := q)) := by
    rw [GlobalTheory.UpqTopology.range_mat]; exact dg_unitary a₀ hc
  exact h
end GlobalTheory.CovTop.VolUp.OneMeasure
