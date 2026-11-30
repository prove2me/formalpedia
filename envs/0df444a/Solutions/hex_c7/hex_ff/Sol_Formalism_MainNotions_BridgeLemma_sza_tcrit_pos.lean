-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sza_tcrit_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:04:39.389859+00:00
-- url     : https://prove2.me/submissions/cafdce53-3b84-461f-bc81-284b89336d59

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
import Theorems.hex_6a.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_sza_v_pos
import Theorems.hex_7f.hex_5e.Thm_Formalism_MainNotions_BridgeLemma_sza_vand_pos
import Theorems.hex_2f.hex_1e.Thm_Formalism_MainNotions_BridgeLemma_sza_ka_pos
import Theorems.hex_fa.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_sza_gg_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) : 0 < Tcrit D u τ := by
  have hka := sza_ka_pos D
  have hrd : 0 < D.host.rdE := by
    have hv := sza_v_pos D
    unfold Formalism.BasicNotions.Host.v at hv
    linarith
  have hgg := sza_gg_pos D
  have hvand := sza_vand_pos D u τ
  have hds : 0 < D.dsig τ := by
    first
    | exact D.dsig_pos τ
    | exact D.hdsig τ
    | exact D.dsig_pos' τ
    | exact D.dsig_spec τ
  have hVV : 0 < VV D τ := by
    unfold Formalism.MainNotions.S.VV
    exact mul_pos hds (Finset.prod_pos fun i _ => by positivity)
  unfold Formalism.MainNotions.S.Tcrit
  apply Real.rpow_pos_of_pos
  exact div_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hka _) (Real.rpow_pos_of_pos hrd _))
    (Real.rpow_pos_of_pos hgg _)) hVV) hvand
end Formalism.MainNotions.BridgeLemma
