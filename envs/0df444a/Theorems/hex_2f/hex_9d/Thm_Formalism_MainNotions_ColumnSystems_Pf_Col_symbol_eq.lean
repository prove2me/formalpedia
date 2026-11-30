-- Prove2me | Theorems.hex_2f.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_symbol_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.symbol_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:49.400674+00:00
-- url     : https://prove2.me/theorems/2f9d9607-86e2-5af8-9ca6-e6b8b6f14612
-- title:
--   Col: symbol eq
-- statement:
--   The Col construction uses the symbol eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymbolEq.lean#L27-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SymbolEq.lean#L27-L84

import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_41.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymbolEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ} {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.symbol_eq (h : PH vecc B ka nu) (R : Type) [CommRing R] {P : Type} [CommRing P]
    (Ψ : MvPolynomial (Fin (N + 1) × Fin (1 + K)) R →+* P) (c : ℤ) (I'' : Finset (Fin K)) :
    Ψ (plTanCol R (muP nu ka) c (Jc nu N c I'')) =
      (∏ t ∈ range (N + 1), if nu t < c ∧ c ≤ nu (t + 1) then Ψ (xOf R (N + 1) (1 + K) t (Fin.castAdd K 0)) else 1) *
        KG c (hsOf ka c) (fun a b => Ψ (xOf R (N + 1) (1 + K) (a + 1) (Fin.natAdd 1 b))) N I'' := by sorry
