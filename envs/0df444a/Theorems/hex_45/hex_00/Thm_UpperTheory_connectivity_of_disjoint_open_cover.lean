-- Prove2me | Theorems.hex_45.hex_00.Thm_UpperTheory_connectivity_of_disjoint_open_cover
-- name    : UpperTheory.connectivity_of_disjoint_open_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:18.209366+00:00
-- url     : https://prove2.me/theorems/4500c729-1de3-578b-8b5e-ce7bbe64f98e
-- title:
--   Upper Theory: connectivity of disjoint open cover
-- statement:
--   The Upper Theory construction uses the connectivity of disjoint open cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectivityOfDisjointOpenCover.lean#L6-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectivityOfDisjointOpenCover.lean#L6-L60

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_35.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectivityOfDisjointOpenCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut

theorem UpperTheory.connectivity_of_disjoint_open_cover :
    LeafProd → A1 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {Z : Scheme.{0}} {ι : Type} (O : ι → Scheme.{0}) (j : ∀ a, O a ⟶ Z) [∀ a, IsOpenImmersion (j a)],
      (∀ a b, a ≠ b → Disjoint (Set.range (j a)) (Set.range (j b))) → (∀ y : Z, ∃ a, y ∈ Set.range (j a)) → ∀ W : Z.Opens,
      (∀ a, Conn R F c (sch.map (j a ⁻¹ᵁ W).ι)) → Conn R F c (sch.map W.ι) := by sorry
