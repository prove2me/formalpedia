-- Prove2me | Theorems.hex_34.hex_30.Thm_GlobalTheory_Hk3_HoweG_GramA_dot_mem
-- name    : GlobalTheory.Hk3.HoweG.GramA.dot_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:38.999267+00:00
-- url     : https://prove2.me/theorems/343078f3-79dd-5071-9357-aaee7f77dad8
-- title:
--   Gram A: dot mem
-- statement:
--   The Gram A construction uses the dot mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianFormIntegralPreimageLattice.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianFormIntegralPreimageLattice.lean#L21-L22

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
import Definitions.hex_e1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormIntegralPreimageLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG GlobalTheory.Hk3.HoweG.GramA
variable {L : Type} [Field L]

theorem GlobalTheory.Hk3.HoweG.GramA.dot_mem (O : Subring L) {n : ℕ} {a b : Fin n → L} (ha : ∀ i, a i ∈ O) (hb : ∀ i, b i ∈ O) : a ⬝ᵥ b ∈ O := by sorry
