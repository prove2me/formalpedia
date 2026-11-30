-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.genMap_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:16:59.962706+00:00
-- url     : https://prove2.me/submissions/6fabe43c-6bf9-4539-87f2-9fd10e51f7b7

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) {U : X.Opens} (h : genPt ξ ∈ U) {q : X} (hq : q ∈ U)
    (hs : genPt ξ ⤳ q) (s : Γ(X, U)) :
    genMap ξ ⟨q, hs⟩ (X.presheaf.germ U q hq s) = secVal ξ U h s := by
  have e := X.presheaf.germ_stalkSpecializes (U := U) hq hs
  simp only [genMap, secVal]
  rw [← e]
  rfl
end GlobalTheory.CompanionTheory.Ar.ChartFin
