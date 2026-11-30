-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szaData_ColumnCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:22:32.090734+00:00
-- url     : https://prove2.me/submissions/955ca5e9-fa7e-4cdc-a970-ed8f23dbd22c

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
import Theorems.hex_f2.hex_41.Thm_Formalism_MainNotions_BridgeLemma_sza_gaG
import Theorems.hex_e1.hex_92.Thm_Formalism_HermitianLatticesTheory_massTelescope_ortho
import Theorems.hex_81.hex_f2.Thm_Formalism_HermitianLatticesTheory_massTelescope_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
    (szaData D u).ColumnCount := by
  have h := (hR (Fin D.R.k → D.host.E) (Formalism.HermitianLatticesTheory.massTelescope_form D.host.E D.R.k)
    (Formalism.HermitianLatticesTheory.massTelescope_lat D.host.E D.R.k) (Formalism.HermitianLatticesTheory.massTelescope_symm D.host.E D.R.k)).1
    (Formalism.HermitianLatticesTheory.massTelescope_ortho D.host.E D.R.k) u
  unfold Formalism.FourierDecayAlt.Sz.SizeData.ColumnCount
  rw [← sza_gaG D u hs, szaData_f]
  show (D.duS u : ℝ) = szaMass D D.R.k * gaG D * (∏ w, vand (uS D u w) / ((Formalism.FourierDecayAlt.Sz.sfac D.R.k : ℕ) : ℝ)) *
    ((((D.mem u).A.T : ℕ) : ℝ) ^ D.R.k - 1) ^ D.R.f
  rw [h]
  unfold Formalism.FourierDecayAlt.Sz.sfac szaMass Tr
  push_cast
  rfl
end Formalism.MainNotions.BridgeLemma
