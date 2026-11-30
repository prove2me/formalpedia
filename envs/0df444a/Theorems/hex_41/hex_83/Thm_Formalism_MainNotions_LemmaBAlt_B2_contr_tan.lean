-- Prove2me | Theorems.hex_41.hex_83.Thm_Formalism_MainNotions_LemmaBAlt_B2_contr_tan
-- name    : Formalism.MainNotions.LemmaBAlt.B2.contr_tan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:17.677055+00:00
-- url     : https://prove2.me/theorems/4183cfdb-f56f-5afc-b4df-7e7a4edee832
-- title:
--   B2: contr tan
-- statement:
--   The B2 construction uses the contr tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L276-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L276-L291

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.contr_tan {o cost : ℕ} {Kj : Finset (Fin (r + K)) → MvPolynomial σ R} {pl : Finset (Fin r) → MvPolynomial σ R}
    {tn : Finset (Fin K) → MvPolynomial σ R} {y : Fin (r + K) → MvPolynomial σ R}
    (hD : ∀ J, weightedHomogeneousComponent wv o (Kj J) = pl (Jp J) * tn (Jt J))
    (hyt : ∀ b, IsW wv (y (Fin.natAdd r b)) cost)
    (hoff : ∀ J, ∀ a, a ∉ Jp J → ∀ e,
      Ord wv (cost + o + 1) ((-1) ^ e * y (Fin.castAdd K a) * Kj (insert (Fin.castAdd K a) J)))
    (J : Finset (Fin (r + K))) :
    weightedHomogeneousComponent wv (cost + o) (contrR y Kj J) =
      pl (Jp J) * contrR (fun b => y (Fin.natAdd r b)) tn (Jt J) := by sorry
