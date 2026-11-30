-- Prove2me | Theorems.hex_26.hex_cc.Thm_Formalism_MainNotions_LemmaBAlt_B2_wedge_pl
-- name    : Formalism.MainNotions.LemmaBAlt.B2.wedge_pl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:59.387136+00:00
-- url     : https://prove2.me/theorems/26cc09c0-4779-4477-bb68-cbba1efa9c19
-- title:
--   B2: wedge pl
-- statement:
--   The B2 construction uses the wedge pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L293-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L293-L311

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

theorem Formalism.MainNotions.LemmaBAlt.B2.wedge_pl {o cost : ℕ} {Kj : Finset (Fin (r + K)) → MvPolynomial σ R} {pl : Finset (Fin r) → MvPolynomial σ R}
    {tn : Finset (Fin K) → MvPolynomial σ R} {y : Fin (r + K) → MvPolynomial σ R}
    (hD : ∀ J, weightedHomogeneousComponent wv o (Kj J) = pl (Jp J) * tn (Jt J))
    (hyp : ∀ a, IsW wv (y (Fin.castAdd K a)) cost)
    (hoff : ∀ J, ∀ b ∈ Jt J, ∀ e,
      Ord wv (cost + o + 1) ((-1) ^ e * y (Fin.natAdd r b) * Kj (J.erase (Fin.natAdd r b))))
    (htn : ∀ J'', J'' ≠ ∅ → tn J'' = 0)
    (J : Finset (Fin (r + K))) :
    weightedHomogeneousComponent wv (cost + o) (wedgeR y Kj J) =
      wedgeR (fun a => y (Fin.castAdd K a)) pl (Jp J) * tn (Jt J) := by sorry
