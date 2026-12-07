-- Prove2me | solution 1 for GlobalTheory.Mem.LevPres.prod_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:43.751641+00:00
-- url     : https://prove2.me/submissions/d0e42e2a-402d-4de7-b622-21543b14ec37

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlockStatement
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopBlockEqOneIffMemColHKStatement
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitionsStatement
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelCharacterTypePrimeEqColumnCharacterStatement
import Definitions.hex_7e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftResidueTwistCharacterEqResCharStatement
import Definitions.hex_e0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimesDisjointTwistChosenPrimesStatement
import Definitions.hex_8c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAdelicFormLevelTypeEqColumnLevel
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevPres
open Formalism.L2.DIV
namespace GlobalTheory.Mem.LevPres
theorem _root_.solution {E : Type} [Field E] [NumberField E] (A' B' A B : Finset (HeightOneSpectrum (𝓞 E))) (hA : A' = A) (hB : B' = B)
    (hd : Disjoint A B) (a b φ : HeightOneSpectrum (𝓞 E) → ℂˣ) (ha : ∀ P ∈ A, φ P = (a P)⁻¹) (hb : ∀ P ∈ B, φ P = (b P)⁻¹) :
    ((∏ P ∈ A', a P) * ∏ P ∈ B', b P)⁻¹ = ∏ w : Formalism.L2.Col.uSG A B, φ w.1 := by
  classical
  subst hA hB
  rw [Finset.prod_coe_sort (Formalism.L2.Col.uSG A' B') φ, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
    ← Finset.prod_congr rfl ha, ← Finset.prod_congr rfl hb]
  convert (Finset.prod_union hd).symm
end GlobalTheory.Mem.LevPres
