-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArchDecay.continuousAt_tauG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:04.738099+00:00
-- url     : https://prove2.me/submissions/21b6b981-9611-4747-b2b5-6b7442ccf23f

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_45.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormulaStatement
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_e6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionLocalBoundContinuous
import Theorems.hex_99.hex_66.Thm_GlobalTheory_CompanionTheory_ArchDecay_wG_ne
import Theorems.hex_3a.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_ArchDecay_continuous_entry__13718ef740a7
import Theorems.hex_c3.hex_35.Thm_GlobalTheory_CompanionTheory_ArchDecay_continuous_wG
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchDecay
namespace GlobalTheory.CompanionTheory.ArchDecay
theorem _root_.solution (g₀ : GL (Fin 2) ℝ) (h : 0 < (g₀.val).det) : ContinuousAt tauG g₀ := by
  unfold tauG
  have h1 := Complex.continuous_ofReal.comp (continuous_entry' 0 1)
  have h2 := Complex.continuous_ofReal.comp (continuous_entry' 0 0)
  exact (h1.add (continuous_const.mul h2)).continuousAt.div continuous_wG.continuousAt (wG_ne g₀ h)
end GlobalTheory.CompanionTheory.ArchDecay
