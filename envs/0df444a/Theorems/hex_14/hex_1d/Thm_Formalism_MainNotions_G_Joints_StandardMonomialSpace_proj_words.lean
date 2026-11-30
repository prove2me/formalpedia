-- Prove2me | Theorems.hex_14.hex_1d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_words
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_words
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:11.578125+00:00
-- url     : https://prove2.me/theorems/141dada1-a8b5-5cb7-83e5-ca3c3b4dfe05
-- title:
--   Standard Monomial Space: proj words
-- statement:
--   The Standard Monomial Space construction uses the proj words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2365-L2392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2365-L2392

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_words {R : Type} [CommRing R] {N r K : ℕ} (LL : Letters (Fin N))
    (hPol1 : ∀ (b : Fin N → ℕ) (P : PPath r N LL b) (I : ℤ → Finset (Fin r)), IsSt P.mu I → Psi R P.mu I ∈ Pol R r b)
    (hPol2 : ∀ (b : Fin N → ℕ) (P : PPath K N LL b) (I : ℤ → Finset (Fin K)), IsSt P.mu I → Psi R P.mu I ∈ Pol R K b)
    (Q Q' : Set ((Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ))) (hQ : ∀ q ∈ Q, proj_HasPaths LL q)
    (c' c'' : Fin N → ℕ)
    (hQQ : ∀ (P1 : PPath r N LL c') (P2 : PPath K N LL c''), (P1.mu, P2.mu) ∈ Q → (P1.mu, P2.mu) ∈ Q')
    (x : MvPolynomial (Fin N × Fin (r + K)) R) (hx : x ∈ XXZ R Q) :
    suppProj R (biSet c' c'') x ∈ XXZ R Q' := by sorry
