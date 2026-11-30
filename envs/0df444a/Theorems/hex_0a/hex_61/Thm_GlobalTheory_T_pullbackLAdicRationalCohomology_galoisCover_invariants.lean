-- Prove2me | Theorems.hex_0a.hex_61.Thm_GlobalTheory_T_pullbackLAdicRationalCohomology_galoisCover_invariants
-- name    : GlobalTheory.T.pullbackLAdicRationalCohomology_galoisCover_invariants
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:05:52.841299+00:00
-- url     : https://prove2.me/theorems/0a61e5ce-7c50-57f1-9fe1-759b5dd3f1fe
-- title:
--   T: pullback LAdic Rational Cohomology galois Cover invariants
-- statement:
--   The T construction uses the pullback LAdic Rational Cohomology galois Cover invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLAdicRationalCohomologyGaloisCoverInvariStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLAdicRationalCohomologyGaloisCoverInvariStatement.lean#L7-L11

import Mathlib
import Definitions.hex_d3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLAdicRationalCohomologyGaloisCoverInvari
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLAdicRationalCohomologyGaloisCoverInvariStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pullbackLAdicRationalCohomology_galoisCover_invariants : ∀ (l : ℕ) [Fact l.Prime] {Y X : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] [Etale f] [Surjective f] (G : Type) [Fintype G]
  (a : G → (Y ⟶ Y)) (ha : ∀ g, a g ≫ f = f),
  IsIso (Sigma.desc (fun g => pullback.lift (a g) (𝟙 Y) (by rw [ha g, Category.id_comp])) : ∐ (fun _ : G => Y) ⟶ pullback f f) → ∀ n i : ℤ, Function.Injective (pullHQ l (sch.map f) n i) ∧
  LinearMap.range (pullHQ l (sch.map f) n i) = ⨅ g, LinearMap.ker (pullHQ l (sch.map (a g)) n i - LinearMap.id) := by sorry
