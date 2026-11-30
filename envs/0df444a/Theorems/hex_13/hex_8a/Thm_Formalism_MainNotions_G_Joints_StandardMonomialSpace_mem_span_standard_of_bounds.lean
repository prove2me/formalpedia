-- Prove2me | Theorems.hex_13.hex_8a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_span_standard_of_bounds
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.mem_span_standard_of_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:15.959084+00:00
-- url     : https://prove2.me/theorems/138ab272-dac0-4dac-a400-000b193a9524
-- title:
--   Standard Monomial Space: mem span standard of bounds
-- statement:
--   The Standard Monomial Space construction uses the mem span standard of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L815-L846
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L815-L846

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.mem_span_standard_of_bounds [IsDomain R] {N n : ℕ} [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ)
    (hA3 : ∀ th M : Fin N → ℤ, A3at R N n LL B th M) (A : MvPolynomial (Fin N × Fin n) R) (hA : A ∈ Pol R n B)
    (Bv Bl : Finset ℤ) :
    A ∈ Submodule.span R {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧
      (∀ i : Fin (N + 1), (∀ X ∈ Bv, (X : WithTop ℤ) ≤ valS LL (pre i) A → X ≤ P.mu i (lastIdx n)) ∧
        (∀ Y ∈ Bl, lam1S LL (pre i) A ≤ (Y : WithBot ℤ) → P.mu i 0 ≤ Y)) ∧ G = Psi R P.mu I} := by sorry
