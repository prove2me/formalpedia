-- Prove2me | Theorems.hex_48.hex_26.Thm_GlobalTheory_BasicOpenLocalExtension_exists_generators
-- name    : GlobalTheory.BasicOpenLocalExtension.exists_generators
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:05.446038+00:00
-- url     : https://prove2.me/theorems/48267291-9dc0-50d6-8369-1ce916863061
-- title:
--   Basic Open Local Extension: exists generators
-- statement:
--   The Basic Open Local Extension construction uses the exists generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L289-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L289-L301

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.BasicOpenLocalExtension.exists_generators {S X : Scheme.{0}} [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) : ∃ s : Finset Γ(X, U), 1 ∈ s ∧
      Subring.closure (Set.range (f.appLE ⊤ U (le_preimage_top f _)) ∪
        Set.range (fun x : s ↦ x.1)) = ⊤ := by sorry
