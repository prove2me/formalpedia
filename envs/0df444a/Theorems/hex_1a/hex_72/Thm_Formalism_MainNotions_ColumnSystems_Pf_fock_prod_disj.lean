-- Prove2me | Theorems.hex_1a.hex_72.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_prod_disj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.fock_prod_disj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:21.714125+00:00
-- url     : https://prove2.me/theorems/1a727ff9-f44a-5f4f-ba18-25d74cede02b
-- title:
--   Pf: fock prod disj
-- statement:
--   The Pf construction uses the fock prod disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L161-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L161-L177

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.fock_prod_disj {J : Type} (A : J → Set σ) (hA : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) (s : Finset J)
    (F G : J → MvPolynomial σ K) (hF : ∀ j, F j ∈ supported K (A j)) (hG : ∀ j, G j ∈ supported K (A j)) :
    fock (∏ j ∈ s, F j) (∏ j ∈ s, G j) = ∏ j ∈ s, fock (F j) (G j) := by sorry
