-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ModelFib.exists_specializes_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T02:39:28.72244+00:00
-- url     : https://prove2.me/submissions/58b7895d-ce3e-4137-9c85-94f1c9217187

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteDvrDominatingValuationStatement
import Definitions.hex_b6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricPowerFreeFunctorialStatement
import Definitions.hex_83.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFreeStatement
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_91.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelFibresPowerFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ModelFib
namespace GlobalTheory.CompanionTheory.Ar.ModelFib
theorem _root_.solution {T : Type*} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T] {S : Set T}
    (hS : Dense S) {g : T} (hg : closure {g} ∈ irreducibleComponents T) : ∃ u ∈ S, g ⤳ u := by
  obtain ⟨o, ho, hne, hle⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hg
  obtain ⟨u, huo, huS⟩ := hS.inter_open_nonempty o ho hne
  exact ⟨u, huS, specializes_iff_mem_closure.mpr (hle huo)⟩
end GlobalTheory.CompanionTheory.Ar.ModelFib
