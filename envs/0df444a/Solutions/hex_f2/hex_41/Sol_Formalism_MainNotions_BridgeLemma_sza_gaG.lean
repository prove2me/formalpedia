-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sza_gaG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:03:59.100354+00:00
-- url     : https://prove2.me/submissions/9f15117e-dd53-488f-883d-d54f0d3cf8a5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_af.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_szaData_f
import Theorems.hex_df.hex_80.Thm_Formalism_MainNotions_BridgeLemma_sza_glCard
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hs : SzaSpl D) : gaG D = (szaData D u).idxCol := by
  have h := hs (fun q => ∏ i ∈ Icc 1 D.R.k, (q ^ i - 1))
  unfold gaG
  rw [h]
  unfold Formalism.FourierDecayAlt.Sz.SizeData.idxCol Formalism.FourierDecayAlt.Sz.colIdx
  rw [szaData_f, sza_glCard, sza_glCard]
  have h0 : ((D.host.g 0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (D.host.g_prime 0).ne_zero
  have h1 : ((D.host.g 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (D.host.g_prime 1).ne_zero
  show _ = ((((D.host.g 0 : ℕ) : ℝ) ^ (D.R.k * (D.R.k - 1) / 2) * _) / ((D.host.g 0 : ℕ) : ℝ) ^ (D.R.k * (D.R.k - 1) / 2)) ^ D.R.f *
    ((((D.host.g 1 : ℕ) : ℝ) ^ (D.R.k * (D.R.k - 1) / 2) * _) / ((D.host.g 1 : ℕ) : ℝ) ^ (D.R.k * (D.R.k - 1) / 2)) ^ D.R.f
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ h0), mul_div_cancel_left₀ _ (pow_ne_zero _ h1)]
  rfl
end Formalism.MainNotions.BridgeLemma
