-- Prove2me | Theorems.hex_01.hex_a3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PrimeTypeWeightPartitions_twGL_val
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions.twGL_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:52:16.097028+00:00
-- url     : https://prove2.me/theorems/01a3969f-511b-5d84-8ad5-df93b8dfb9c9
-- title:
--   Prime Type Weight Partitions: tw GL val
-- statement:
--   The Prime Type Weight Partitions construction uses the tw GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PrimeTypeRows.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PrimeTypeRows.lean#L27-L31

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {Γ O : Type} [Group Γ] [CommRing O] {n : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions.twGL_val (r : Γ →* GL (Fin n) O) (χ : Γ →* Oˣ) (g : Γ) :
    ((twGL r χ g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O) =
      ((χ g : Oˣ) : O) • (r g : Matrix (Fin n) (Fin n) O) := by sorry
