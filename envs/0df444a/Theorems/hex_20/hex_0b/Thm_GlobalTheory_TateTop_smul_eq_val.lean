-- Prove2me | Theorems.hex_20.hex_0b.Thm_GlobalTheory_TateTop_smul_eq_val
-- name    : GlobalTheory.TateTop.smul_eq_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:22:49.868533+00:00
-- url     : https://prove2.me/theorems/200b7df9-abb3-4562-b66c-c1c348e8d26d
-- title:
--   Tate Top: smul eq val
-- statement:
--   The Tate Top construction uses the smul eq val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L94-L99

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}

theorem GlobalTheory.TateTop.smul_eq_val (hM : ∀ m : M, (l : ℤ_[l]) ^ r • m = 0) (a : ℤ_[l]) (m : M) :
    a • m = (PadicInt.toZModPow r a).val • m := by sorry
