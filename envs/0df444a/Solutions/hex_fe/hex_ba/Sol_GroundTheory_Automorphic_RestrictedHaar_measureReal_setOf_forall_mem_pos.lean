-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.measureReal_setOf_forall_mem_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:44:20.123235+00:00
-- url     : https://prove2.me/submissions/626da59d-b6af-4d02-af9d-14d11422f360

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_a0.hex_7e.Thm_GroundTheory_Automorphic_RestrictedHaar_isCompact_setOf_forall_mem
import Theorems.hex_e9.hex_72.Thm_GroundTheory_Automorphic_RestrictedHaar_measure_setOf_forall_mem_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (μ : Measure (Πʳ i, [G i, (C i : Set (G i))]))
    [μ.IsHaarMeasure] :
    0 < μ.real {x : Πʳ i, [G i, (C i : Set (G i))] | ∀ i, x i ∈ C i} :=
  ENNReal.toReal_pos (measure_setOf_forall_mem_pos C hCo μ).ne'
    (isCompact_setOf_forall_mem C hCo hCc).measure_lt_top.ne
end GroundTheory.Automorphic.RestrictedHaar
