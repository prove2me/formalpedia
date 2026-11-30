-- Prove2me | Theorems.hex_0b.hex_4e.Thm_Formalism_MainNotions_G_ColumnFamilies_Kcol_eq_pathWord
-- name    : Formalism.MainNotions.G.ColumnFamilies.Kcol_eq_pathWord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:31:18.956435+00:00
-- url     : https://prove2.me/theorems/0b4e64bc-a6e8-5fe1-a3f1-88f87ccee88f
-- title:
--   Column Families: Kcol eq path Word
-- statement:
--   The Column Families construction uses the Kcol eq path Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/KcolEqPathWord.lean#L47-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/KcolEqPathWord.lean#L47-L94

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

theorem Formalism.MainNotions.G.ColumnFamilies.Kcol_eq_pathWord (R : Type*) [CommRing R] {n N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ}
    (P : PPath n N LL B) (c : ℤ) (j : ℕ) (hj : j ≤ N) (J : Finset (Fin n)) :
    rename (iv N n) (Kcol R P.mu c j J) =
      Formalism.InvariantFactorPaths.GelfandTsetlinBases.pathWord (isV LL) (ext P.mu) c
        (fun i a => (X (i, a) : MvPolynomial (ℕ × Fin n) R)) j J := by sorry
