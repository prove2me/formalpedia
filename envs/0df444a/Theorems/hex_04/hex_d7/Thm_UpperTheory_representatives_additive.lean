-- Prove2me | Theorems.hex_04.hex_d7.Thm_UpperTheory_representatives_additive
-- name    : UpperTheory.representatives_additive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:40:39.297563+00:00
-- url     : https://prove2.me/theorems/04d7d2af-8813-5ec1-bb66-836152acf0c4
-- title:
--   Upper Theory: representatives additive
-- statement:
--   The Upper Theory construction uses the representatives additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentativesAdditive.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RepresentativesAdditive.lean#L9-L34

import Mathlib
import Definitions.hex_fd.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SlopeTestRemainingChoices
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyRepresentatives
import Definitions.hex_5d.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentativesAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Et

theorem UpperTheory.representatives_additive :
    SlopeTestRemainingChoices → (∀ (R : Type) [CommRing R] (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (n : ℤ) (z : Sec ((res R F).X n) U) (c : H R (sch.obj U) F n), Rep z c → Rep (Sec.res g z) (pull R (sch.map g) F n c)) ∧
      (∀ (R : Type) [CommRing R] (I : Cx R) (U : Scheme.{0}) (n : ℤ) {ι : Type} (t : Finset ι) (z : ι → Sec (I.X n) U) (c : ι → _), (∀ b, Rep (z b) (c b)) → Rep (∑ b ∈ t, z b) (∑ b ∈ t, c b)) ∧
      ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}) (i : ℤ) (ζ : Prim q Γ(U, ⊤)), Rep (resGen i ζ) (rootClass i ζ) := by sorry
