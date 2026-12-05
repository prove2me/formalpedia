-- Prove2me | Theorems.hex_45.hex_d4.Thm_GlobalTheory_T_primeLevelStructureData_ranks_mod_prime
-- name    : GlobalTheory.T.primeLevelStructureData_ranks_mod_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:37:03.741075+00:00
-- url     : https://prove2.me/theorems/45d471cd-deac-5fc4-a72f-6ec357ceda5b
-- title:
--   T: prime Level Structure Data ranks mod prime
-- statement:
--   The T construction uses the prime Level Structure Data ranks mod prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeLevelStructureDataRanksModPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeLevelStructureDataRanksModPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLevelStructureDataRanksModPrime
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_ff.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLevelStructureDataRanksModPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primeLevelStructureData_ranks_mod_prime : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T → (∀ P c, Module.finrank (Res P.1) (A.lv P c) = n) ∧ ∀ P c, Module.finrank (Res P.1) (A.lk P c) = n := by sorry
