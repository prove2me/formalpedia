-- Prove2me | Theorems.hex_20.hex_40.Thm_GroundTheory_Automorphic_RestrictedHaar_finprod_eq_prod_of_mem_box
-- name    : GroundTheory.Automorphic.RestrictedHaar.finprod_eq_prod_of_mem_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:50.390293+00:00
-- url     : https://prove2.me/theorems/20407487-0f23-459f-8947-48a256d351d7
-- title:
--   Restricted Haar: finprod eq prod of mem box
-- statement:
--   The Restricted Haar construction uses the finprod eq prod of mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L363-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L363-L368

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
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
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]

theorem GroundTheory.Automorphic.RestrictedHaar.finprod_eq_prod_of_mem_box {F : ∀ i, G i → ℂ} {T : Finset ι} (hT : ∀ i ∉ T, ∀ c ∈ C i, F i c = 1)
    {x : Πʳ i, [G i, (C i : Set (G i))]} (hx : x ∈ box C T) :
    ∏ᶠ i, F i (x i) = ∏ i ∈ T, F i (x i) := by sorry
