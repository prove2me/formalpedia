-- Prove2me | Theorems.hex_3a.hex_13.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_span_wordMonomialProducts
-- name    : Formalism.MainNotions.G.ColumnFamilies.mem_span_wordMonomialProducts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:30:01.665077+00:00
-- url     : https://prove2.me/theorems/3a1355b9-ecad-56e1-ad27-706dd649e4c0
-- title:
--   Column Families: mem span word Monomial Products
-- statement:
--   The Column Families construction uses the mem span word Monomial Products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/CardPathIndexWeightMemEqMulChoose.lean#L136-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/CardPathIndexWeightMemEqMulChoose.lean#L136-L150

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {n : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.mem_span_wordMonomialProducts (hT : RestTop) (hF : RestSplit) (k : Type) [Field k] {i N : ℕ} (hi : i ≤ N)
    (isVec : ℕ → Bool) (B : ℕ → ℕ) (pi : Set (Fin n → ℤ)) (hpi : LowerC pi) (G : MvPolynomial (ℕ × Fin n) k)
    (hG : G ∈ polB k n N B) (hg : GoodC k isVec i pi G) :
    G ∈ Submodule.span k (Set.range (pathExponentMonomial k n i N isVec B pi)) := by sorry
