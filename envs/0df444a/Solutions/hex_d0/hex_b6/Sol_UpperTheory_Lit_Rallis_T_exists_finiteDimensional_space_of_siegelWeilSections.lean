-- Prove2me | solution 1 for UpperTheory.Lit.Rallis.T.exists_finiteDimensional_space_of_siegelWeilSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:48:31.69315+00:00
-- url     : https://prove2.me/submissions/0007adf4-8fcd-4e44-9f34-f783654758fe

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Theorems.hex_05.hex_e4.Thm_UpperTheory_Lit_Rallis_SWFinSpan_swSec_mem_finiteDimensional
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
namespace _root_.UpperTheory.Lit.Rallis.T
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (χ : (AE D)ˣ →* Circle) (om : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)), IsWeilDatumO ψ (dblSp A) B 1 χ om → ∀ (ν : Measure (WO A B)) (𝓨 : Set (WO A B)), IsCovolOne (ratL B A) ν 𝓨 → ∀ a : GL (Fin A.rank) (AE D), HasIwasawa D.sp.cm.sig (dblSp A).gram (Khat A a) → ∀ (n : ℕ) (α : Fin n → Khat A a → ℂ), ∃ X₀ : Submodule ℂ (GA D (dblSp A) → ℂ), FiniteDimensional ℂ X₀ ∧ ∀ φ, IsThetaFunO ψ (dblSp A) B φ → ∀ β : Fin n → ℂ, (∀ k : Khat A a, swSec A B om ν 𝓨 φ k = ∑ i, β i * α i k) → swSec A B om ν 𝓨 φ ∈ X₀ := by
  first | exact @UpperTheory.Lit.Rallis.SWFinSpan.swSec_mem_finiteDimensional | exact UpperTheory.Lit.Rallis.SWFinSpan.swSec_mem_finiteDimensional | (intros; apply UpperTheory.Lit.Rallis.SWFinSpan.swSec_mem_finiteDimensional <;> assumption)
end _root_.UpperTheory.Lit.Rallis.T
