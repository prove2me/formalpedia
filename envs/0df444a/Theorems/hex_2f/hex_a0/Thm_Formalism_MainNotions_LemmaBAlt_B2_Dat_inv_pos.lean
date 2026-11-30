-- Prove2me | Theorems.hex_2f.hex_a0.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_inv_pos
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Dat.inv_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:54.550141+00:00
-- url     : https://prove2.me/theorems/2fa01f81-ae19-5d7f-a16c-8bad39258115
-- title:
--   Dat: inv pos
-- statement:
--   The Dat construction uses the inv pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L420-L579
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L420-L579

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
open Formalism.MainNotions.LemmaBAlt.B2.Dat
variable {N : ℕ} (d : Dat N r K σ R wv) (c : ℤ)

theorem Formalism.MainNotions.LemmaBAlt.B2.Dat.inv_pos (hc : 1 ≤ c) (h0 : d.hs 0 = 0) : ∀ j, j ≤ N →
    (∀ w, (∀ i, i < j → w ≤ d.om i) → ∀ J,
      Ord wv (d.o j + (min (d.hs j) r - (Jp J).card) * w) (d.Kf c j J)) ∧
    ∀ J, weightedHomogeneousComponent wv (d.o j) (d.Kf c j J) = d.pl c j (Jp J) * d.tn c j (Jt J) := by sorry
