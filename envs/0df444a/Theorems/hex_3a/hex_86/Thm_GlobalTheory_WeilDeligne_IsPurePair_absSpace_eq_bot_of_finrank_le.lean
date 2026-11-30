-- Prove2me | Theorems.hex_3a.hex_86.Thm_GlobalTheory_WeilDeligne_IsPurePair_absSpace_eq_bot_of_finrank_le
-- name    : GlobalTheory.WeilDeligne.IsPurePair.absSpace_eq_bot_of_finrank_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:56:08.83516+00:00
-- url     : https://prove2.me/theorems/3a86591d-03a1-5e37-ad66-b01b7d36fa52
-- title:
--   Is Pure Pair: abs Space eq bot of finrank le
-- statement:
--   The Is Pure Pair construction uses the abs Space eq bot of finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedFrobeniusEigenvalueSizes.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedFrobeniusEigenvalueSizes.lean#L8-L26

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedFrobeniusEigenvalueSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne

theorem GlobalTheory.WeilDeligne.IsPurePair.absSpace_eq_bot_of_finrank_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {q : ℝ} {f N : End ℂ V} (hp : IsPurePair q f N) (hN : IsNilpotent N)
    {i : ℤ} (hi : (finrank ℂ V : ℤ) ≤ |i|) : absSpace f (q ^ ((i : ℝ) / 2)) = ⊥ := by sorry
