-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szaData_Dstar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:08:39.681857+00:00
-- url     : https://prove2.me/submissions/8ebaaa8e-a436-4e2f-899b-a9ee1c8d9c73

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
import Theorems.hex_7d.hex_a4.Thm_Formalism_MainNotions_BridgeLemma_szaData_n
import Theorems.hex_6a.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_sza_idxRows
import Theorems.hex_e1.hex_92.Thm_Formalism_HermitianLatticesTheory_massTelescope_ortho
import Theorems.hex_81.hex_f2.Thm_Formalism_HermitianLatticesTheory_massTelescope_symm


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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hR : LocalBesselAndTopKernel.FamilyMidVolume D) (hs : SzaSpl D) :
    (szaData D u).Dstar = D.what₂.Dstar := by
  have h := (hR (Fin D.R.r → D.host.E) (Formalism.HermitianLatticesTheory.massTelescope_form D.host.E D.R.r)
    (Formalism.HermitianLatticesTheory.massTelescope_lat D.host.E D.R.r) (Formalism.HermitianLatticesTheory.massTelescope_symm D.host.E D.R.r)).2
    (Formalism.HermitianLatticesTheory.massTelescope_ortho D.host.E D.R.r)
  unfold Formalism.FourierDecayAlt.Sz.SizeData.Dstar
  rw [← sza_idxRows D u hs, szaData_n, h]
  rfl
end Formalism.MainNotions.BridgeLemma
