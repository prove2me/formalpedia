-- Prove2me | Theorems.hex_28.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BigBlockCharacters_hasChars_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters.hasChars_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:59:56.895275+00:00
-- url     : https://prove2.me/theorems/28769fcd-54e4-595c-9754-172d0971f7cd
-- title:
--   Big Block Characters: has Chars iff
-- statement:
--   The Big Block Characters construction uses the has Chars iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BigBlockCharacters.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BigBlockCharacters.lean#L63-L66

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BigBlockCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters
open NumberField IsDedekindDomain
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {i d : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters.hasChars_iff {G : LogFGL v d} {u : Fin i → Fin d → C} (hu : IsSatFrame v u) (r : EReal) :
    HasChars G u r ↔ ∃ l : Fin i → Fin d → C, (∀ b, IsCharLog G (l b)) ∧ toE (v (pairDet l u)) ≤ r := by sorry
