-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.finprod_regroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:47.713554+00:00
-- url     : https://prove2.me/submissions/90a05fa4-75df-4e85-9d9f-1572e299bf76

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d3.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacter
import Theorems.hex_36.hex_77.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_mem_fib
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
open GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
theorem _root_.solution {N : Type*} [CommMonoid N] (f : PlK K → N) (hf : (Function.mulSupport f).Finite) :
    (Function.mulSupport fun v : Pl => ∏ w ∈ fib K v, f w).Finite ∧
      ∏ᶠ v : Pl, ∏ w ∈ fib K v, f w = ∏ᶠ w, f w := by
  classical
  set S0 : Finset Pl := hf.toFinset.image vOf with hS0
  have hsub : Function.mulSupport (fun v : Pl => ∏ w ∈ fib K v, f w) ⊆ (S0 : Set Pl) := by
    intro v hv
    obtain ⟨w, hw, hfw⟩ := Finset.exists_ne_one_of_prod_ne_one hv
    rw [Finset.mem_coe, hS0, Finset.mem_image]
    exact ⟨w, hf.mem_toFinset.mpr hfw, mem_fib.mp hw⟩
  refine ⟨S0.finite_toSet.subset hsub, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, ← Finset.prod_biUnion]
  · refine (finprod_eq_prod_of_mulSupport_subset f fun w hw => ?_).symm
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨vOf w, Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hw), mem_fib.mpr rfl⟩
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun w hw hw' => hab ?_
    exact (mem_fib.mp hw).symm.trans (mem_fib.mp hw')
end GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
