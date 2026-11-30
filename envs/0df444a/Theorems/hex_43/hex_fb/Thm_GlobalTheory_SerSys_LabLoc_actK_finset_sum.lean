-- Prove2me | Theorems.hex_43.hex_fb.Thm_GlobalTheory_SerSys_LabLoc_actK_finset_sum
-- name    : GlobalTheory.SerSys.LabLoc.actK_finset_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:54:12.999372+00:00
-- url     : https://prove2.me/theorems/43fb9936-2073-4862-b699-6bab93e9ca54
-- title:
--   Lab Loc: act K finset sum
-- statement:
--   The Lab Loc construction uses the act K finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L42-L50

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NeZeroOfMemRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.LabLoc
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.SerSys.LabLoc.actK_finset_sum {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) ℚ_[g]) V) {ι : Type} (T : Finset ι) (a : ι → MonoidAlgebra ℂ (Gn g n)) :
    actK ρ (∑ i ∈ T, a i) = ∑ i ∈ T, actK ρ (a i) := by sorry
