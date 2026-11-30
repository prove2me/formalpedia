-- Prove2me | Theorems.hex_27.hex_c5.Thm_UpperTheory_connectivity_of_cech_disjoint_cover
-- name    : UpperTheory.connectivity_of_cech_disjoint_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:05.806277+00:00
-- url     : https://prove2.me/theorems/27c50598-daf9-5103-8201-419d45d3c3ed
-- title:
--   Upper Theory: connectivity of cech disjoint cover
-- statement:
--   The Upper Theory construction uses the connectivity of cech disjoint cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectivityOfCechDisjointCover.lean#L77-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ConnectivityOfCechDisjointCover.lean#L77-L97

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_ed.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechNerveRepresentableDisjoint
import Definitions.hex_22.hex_0e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechNerveRestrictOpen
import Definitions.hex_07.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ConnectivityOfCechDisjointCover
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

theorem UpperTheory.connectivity_of_cech_disjoint_cover :
    LeafLevel → A1 → A2 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {V Y : Scheme.{0}} (f : V ⟶ Y) [Surjective f], (∃ (ι : Type) (O : ι → Scheme.{0}) (j : ∀ a, O a ⟶ V), (∀ a, IsOpenImmersion (j a)) ∧ (∀ a b, a ≠ b → Disjoint (Set.range (j a)) (Set.range (j b))) ∧ (∀ y : V, ∃ a, y ∈ Set.range (j a)) ∧ ∀ a, IsOpenImmersion (j a ≫ f)) → ∀ W : Y.Opens,
      Conn R F c (sch.map (f ⁻¹ᵁ W).ι) → (∀ (Z : Scheme.{0}) (g : Z ⟶ Y), (∃ (ι : Type) (O : ι → Scheme.{0}) (j : ∀ a, O a ⟶ Z), (∀ a, IsOpenImmersion (j a)) ∧ (∀ a b, a ≠ b → Disjoint (Set.range (j a)) (Set.range (j b))) ∧ (∀ y : Z, ∃ a, y ∈ Set.range (j a)) ∧ ∀ a, IsOpenImmersion (j a ≫ g)) → Conn R F (c - 1) (sch.map (g ⁻¹ᵁ W).ι)) → Conn R F c (sch.map W.ι) := by sorry
