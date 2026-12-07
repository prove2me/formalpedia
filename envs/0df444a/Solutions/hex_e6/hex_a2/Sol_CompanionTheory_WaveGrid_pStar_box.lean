-- Prove2me | solution 1 for CompanionTheory.WaveGrid.pStar_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:08.613989+00:00
-- url     : https://prove2.me/submissions/24aadec9-b36f-47e4-94cd-a9228e7e99b7

import Definitions.hex_0c.hex_c6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_AsmDiff
import Definitions.hex_1b.hex_d6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GridsText
import Definitions.hex_bf.hex_08.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimBdSh
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Theorems.hex_bb.hex_66.Thm_CompanionTheory_LimBd_Main_eigStr_of_steps
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants
open CompanionTheory.LimBd.Main (GfPoly SpanPow CoefSmooth CoefCC CoefEig PhZero BetaInfZero ZuckT ZuckDualT Box KDecay
  eigStr_of_steps)
open CompanionTheory.WaveGrid.Coef
namespace CompanionTheory.WaveGrid
theorem _root_.solution {n : ℕ} {lam lam' : Fin n → ℝ} {e d c : ℝ} (h : lam' ∈ Box lam e) (hd : 0 ≤ d) (hc : e + d ≤ c)
    (y : ℝ) : CompanionTheory.LimBd.Main.PStar lam' d y ≤ PStar lam c y := by
  refine Finset.prod_le_prod (fun _ _ => add_nonneg (abs_nonneg _) hd) fun s _ => ?_
  have h1 := h s
  have h2 := abs_add_le (y + lam s) (lam' s - lam s)
  rw [show y + lam s + (lam' s - lam s) = y + lam' s by ring] at h2
  linarith
end CompanionTheory.WaveGrid
