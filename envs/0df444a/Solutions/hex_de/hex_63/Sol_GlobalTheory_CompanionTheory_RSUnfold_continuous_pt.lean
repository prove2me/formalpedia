-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnfold.continuous_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:33:46.813596+00:00
-- url     : https://prove2.me/submissions/5b9d8359-c5c1-42b2-9831-8c068cdc7470

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
import Theorems.hex_66.hex_78.Thm_GlobalTheory_CompanionTheory_RSUnfold_continuous_unipotentGL2
import Theorems.hex_a5.hex_89.Thm_GlobalTheory_CompanionTheory_RSUnfold_continuous_diagGL2
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold
namespace GlobalTheory.CompanionTheory.RSUnfold
theorem _root_.solution {Y : Type*} [TopologicalSpace Y] {x : Y → 𝔸[ℚ]} {a z : Y → Jd} {κ : Y → G2}
    (hx : Continuous x) (ha : Continuous a) (hz : Continuous z) (hκ : Continuous κ) :
    Continuous fun y => pt (x y) (a y) (z y) (κ y) := by
  unfold pt
  have h1 : Continuous fun y => (uni2 (x y) : G2) := continuous_unipotentGL2.comp hx
  have h2 : Continuous fun y => (dg2 (a y) 1 : G2) := continuous_diagGL2.comp (ha.prodMk continuous_const)
  have h3 : Continuous fun y => (dg2 (z y) (z y) : G2) := continuous_diagGL2.comp (hz.prodMk hz)
  exact ((h1.mul h2).mul h3).mul hκ
end GlobalTheory.CompanionTheory.RSUnfold
