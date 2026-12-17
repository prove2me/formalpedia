-- Prove2me | solution 1 for GlobalTheory.LocM.redMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:09.373652+00:00
-- url     : https://prove2.me/submissions/de3101ce-b207-4e00-ae79-889eb71a724e

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomAppHomOfRestrictImage
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsFiniteQCHomModOfExact
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.VB GlobalTheory.PtNorm
open GlobalTheory GlobalTheory.LocM
variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
namespace GlobalTheory.LocM
theorem _root_.solution {F G H : 𝒜} {n m : ℕ} (h : n ∣ m) (φ : modN F m ⟶ modN G m) (ψ : modN G m ⟶ modN H m) :
    redMap h (φ ≫ ψ) = redMap h φ ≫ redMap h ψ := by
  rw [← cancel_epi (modNRed F h), modNRed_redMap, modNRed_redMap_assoc, modNRed_redMap, Category.assoc]
end GlobalTheory.LocM
