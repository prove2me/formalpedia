-- Prove2me | Theorems.hex_0e.hex_75.Thm_GlobalTheory_XiCounterexample_fin_of_rat_tame
-- name    : GlobalTheory.XiCounterexample.fin_of_rat_tame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:24:52.925337+00:00
-- url     : https://prove2.me/theorems/0e75666f-e345-543c-8b97-0ffca6cb7b8e
-- title:
--   Xi Counterexample: fin of rat tame
-- statement:
--   The Xi Counterexample construction uses the fin of rat tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsXiOKEvenRamified.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsXiOKEvenRamified.lean#L27-L34

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_dc.hex_ce.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsXiOKEvenRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.XiCounterexample
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.FinalJoin
open GlobalTheory.NormOneChar
open scoped TensorProduct

theorem GlobalTheory.XiCounterexample.fin_of_rat_tame (D : D7) (N : ℕ) (hN : 0 < N) (xi : (AfE D)ˣ →* ℂˣ)
    (h1 : ∀ (x : (AfE D)ˣ) (a : D.host.E), (x : AfE D) = 1 ⊗ₜ a → NormOne x → xi x = 1)
    (h2 : ∀ x, NormOne x → CongOne N x → xi x = 1) : ∃ m : ℕ, 0 < m ∧ ∀ x, NormOne x → xi x ^ m = 1 := by sorry
