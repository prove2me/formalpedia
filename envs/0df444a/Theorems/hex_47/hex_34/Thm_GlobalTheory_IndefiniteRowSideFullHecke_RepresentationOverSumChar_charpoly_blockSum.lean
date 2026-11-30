-- Prove2me | Theorems.hex_47.hex_34.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RepresentationOverSumChar_charpoly_blockSum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar.charpoly_blockSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:58:28.448971+00:00
-- url     : https://prove2.me/theorems/47343dad-42ae-595c-b6b4-3945c61ec214
-- title:
--   Representation Over Sum Char: charpoly block Sum
-- statement:
--   The Representation Over Sum Char construction uses the charpoly block Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationOverSumChar.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationOverSumChar.lean#L34-L44

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N
variable {O Γ : Type} [CommRing O] [Group Γ]

theorem GlobalTheory.IndefiniteRowSideFullHecke.RepresentationOverSumChar.charpoly_blockSum {r : ℕ} (t : ℕ) (ρ : Γ →* GL (Fin r) O) (χ : ℕ → (Γ →* Oˣ)) (g : Γ) :
    (blockSum t ρ χ g).charpoly =
      ((ρ g : GL (Fin r) O) : Matrix (Fin r) (Fin r) O).charpoly *
        ∏ c ∈ Finset.Icc 1 t, (X - C ((χ c g : Oˣ) : O)) := by sorry
