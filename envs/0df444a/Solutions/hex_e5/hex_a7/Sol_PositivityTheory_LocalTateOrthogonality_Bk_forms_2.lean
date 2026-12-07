-- Prove2me | solution 2 for PositivityTheory.LocalTateOrthogonality.Bk.forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:55.681121+00:00
-- url     : https://prove2.me/submissions/d9cf07ee-b62c-4749-9e4d-7b39a5804235

import Mathlib
import Definitions.hex_f6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2OfFiniteDuality
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_d6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ActQIsLocallyConstant
import Definitions.hex_66.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsTorRange
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_H2LineOfTateH2AndCoboundaries
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_T2SpaceOfLatticeNhdsBasis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
import Definitions.hex_1f.hex_95.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsDivClass
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_EquivariantB
import Definitions.hex_07.hex_a5.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_BkMain
import Theorems.hex_90.hex_f2.Thm_PositivityTheory_LocalTateOrthogonality_Bk_dualL_of_fin
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_57.hex_19.Thm_GlobalTheory_CompanionTheory_BKTorsion_main
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_CompanionTheory_FinCoc_finZQ_of_duality
import Theorems.hex_76.hex_53.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_cobLO_of_fin_inj
import Theorems.hex_87.hex_64.Thm_GlobalTheory_CompanionTheory_LocDual_Kernels_nondegL
import Theorems.hex_bc.hex_b0.Thm_GlobalTheory_CompanionTheory_LocDual_Q_dualQ_of_topInj
import Theorems.hex_6f.hex_31.Thm_GlobalTheory_CompanionTheory_LocDual_TI_main
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_CompanionTheory_LocDual_Top_h2_line_of_tate_h2_and_coboundaries
import Theorems.hex_e1.hex_63.Thm_GlobalTheory_CompanionTheory_TdDualD_dualD_of_dualQ
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_Cyc_tateH2_of_finite_duality
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_77.hex_0a.Thm_GlobalTheory_TateDualFil_main
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_3b.hex_19.Thm_UpperTheory_Reformulated_B_DYdc6_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution (hT : Formalism.GaloisCohomology.LocalTateDualityK) (hE : Formalism.GaloisCohomology.LocalEulerCharK) (D : D7) (l : ℕ)
    [Fact l.Prime] (K : FinExt l) :
    FinZQ ((D.loc l).PD K) ∧ TopInj ((D.loc l).PD K) ∧ DualQ ((D.loc l).PD K) ∧
      DualD ((D.loc l).PD K) ∧ CobLO ((D.loc l).PD K) ∧ TopLine ((D.loc l).PD K) ∧
      NondegL ((D.loc l).PD K) ∧ DualL ((D.loc l).PD K) := by
  have hFin : FinZQ ((D.loc l).PD K) := GlobalTheory.CompanionTheory.FinCoc.finZQ_of_duality hT hE D l K
  have hTop : TopInj ((D.loc l).PD K) := TI.main hT D l K
  have hQ : DualQ ((D.loc l).PD K) := Q.dualQ_of_topInj hT D l K hTop
  have hD : DualD ((D.loc l).PD K) := GlobalTheory.CompanionTheory.TdDualD.dualD_of_dualQ D l K hFin hQ
  have hCob : CobLO ((D.loc l).PD K) := CobDetect.cobLO_of_fin_inj D l K hFin hTop
  have hH2 : LocalTateTopDegree ((D.loc l).PD K) := GlobalTheory.Cyc.tateH2_of_finite_duality D hT l K
  have hLine : TopLine ((D.loc l).PD K) := Top.h2_line_of_tate_h2_and_coboundaries D l K hH2 hCob
  have hNd : NondegL ((D.loc l).PD K) := Kernels.nondegL D l K hD hCob
  exact ⟨hFin, hTop, hQ, hD, hCob, hLine, hNd, dualL_of_fin D l K hFin hLine hNd⟩
end PositivityTheory.LocalTateOrthogonality.Bk
