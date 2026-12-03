-- Prove2me | Theorems.hex_32.hex_c1.Thm_GlobalTheory_MemLoc_eq_zero_of_forall_xi_pow_dvd
-- name    : GlobalTheory.MemLoc.eq_zero_of_forall_xi_pow_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:08.052864+00:00
-- url     : https://prove2.me/theorems/32c11f9a-840b-54ea-93ff-9b40482a2939
-- title:
--   Mem Loc: eq zero of forall xi pow dvd
-- statement:
--   The Mem Loc construction uses the eq zero of forall xi pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfForallXiPowDvd.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfForallXiPowDvd.lean#L71-L88

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfForallXiPowDvd
import Theorems.hex_bb.hex_8c.Thm_Reformulated_AutPerF_Ainf_eq_zero_of_forall_xi_pow_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
open XiHaus

theorem GlobalTheory.MemLoc.eq_zero_of_forall_xi_pow_dvd (l : ℕ) [Fact l.Prime] (e : Per.Fl l) (he : IsEps e)
    (a : Per.Ainf l) (ha : ∀ n : ℕ, xi e ^ n ∣ a) : a = 0 := by sorry
