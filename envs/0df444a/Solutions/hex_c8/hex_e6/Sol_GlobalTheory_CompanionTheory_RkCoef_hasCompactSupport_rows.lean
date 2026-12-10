-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RkCoef.hasCompactSupport_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:48:30.364494+00:00
-- url     : https://prove2.me/submissions/5c0623b3-5e31-4f87-9db4-d4ef39061eb6

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_ed.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierCoefficientConjugation
import Definitions.hex_e7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalForm
import Definitions.hex_c9.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankDirectSumHermitianLt
import Definitions.hex_9f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviFactor
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionLeftInvariantRationalParabolic
import Definitions.hex_07.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvariance
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResEtaOfIsWeilSch
import Definitions.hex_97.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendByZeroHermitianVal
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_TowerResNonzero_lattice_ratMx
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L GlobalTheory.CompanionTheory.PcFc GlobalTheory.CompanionTheory.FourierN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RkCoef
variable {D : D7} {a b c n r t : ℕ}
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.CompanionTheory.RkCoef
theorem _root_.solution {η : Fin r → Mx D 1 t → ℂ} (h : ∀ i, HasCompactSupport (η i)) :
    HasCompactSupport (fun y : Mx D r t => ∏ i, η i (y.submatrix (fun _ => i) id)) := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.TowerResNonzero.lattice_ratMx D r t
  let f : (Fin r → Mx D 1 t) → Mx D r t := fun u => Matrix.of fun i j => u i 0 j
  have hf : Continuous f := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_apply i).matrix_elem 0 j
  have hK : IsCompact (f '' Set.pi Set.univ fun i => tsupport (η i)) :=
    (isCompact_univ_pi fun i => h i).image hf
  refine HasCompactSupport.intro hK fun y hy => ?_
  by_contra hne
  apply hy
  refine ⟨fun i => y.submatrix (fun _ => i) id, fun i _ => ?_, ?_⟩
  · apply subset_tsupport
    intro h0
    exact hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  · ext i j
    rfl
end GlobalTheory.CompanionTheory.RkCoef
