-- Prove2me | Theorems.hex_10.hex_15.Thm_Formalism_MainNotions_G_ColumnFamilies_wedgeR_eq_wedgeF
-- name    : Formalism.MainNotions.G.ColumnFamilies.wedgeR_eq_wedgeF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:40:38.276386+00:00
-- url     : https://prove2.me/theorems/10155e84-9ac5-4fb4-9a5b-b7d5477fe5e3
-- title:
--   Column Families: wedge R eq wedge F
-- statement:
--   The Column Families construction uses the wedge R eq wedge F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/KcolEqPathWord.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/KcolEqPathWord.lean#L12-L18

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_4d.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_KcolEqPathWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.G.ColumnFamilies.wedgeR_eq_wedgeF {n : ℕ} {P : Type*} [CommRing P] (x : Fin n → P) (K : Finset (Fin n) → P) :
    wedgeR x K = Formalism.InvariantFactorPaths.GelfandTsetlinBases.wedgeF K x := by sorry
