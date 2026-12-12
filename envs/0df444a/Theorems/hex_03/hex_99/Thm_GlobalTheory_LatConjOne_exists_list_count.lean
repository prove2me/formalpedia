-- Prove2me | Theorems.hex_03.hex_99.Thm_GlobalTheory_LatConjOne_exists_list_count
-- name    : GlobalTheory.LatConjOne.exists_list_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:31:08.073034+00:00
-- url     : https://prove2.me/theorems/03991cd2-a7e7-509e-9450-79cfdf6de1a1
-- title:
--   Lat Conj One: exists list count
-- statement:
--   The Lat Conj One construction uses the exists list count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordInEqOfJet.lean#L17-L20

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_71.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordInEqOfJet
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
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD cWt risingFactor DerivFormula)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn)
open scoped Classical
open GlobalTheory GlobalTheory.LatConjOne

theorem GlobalTheory.LatConjOne.exists_list_count {I : Type} [Fintype I] [DecidableEq I] (κ : I → ℕ) : ∃ u : List I, ∀ i, u.count i = κ i := by sorry
