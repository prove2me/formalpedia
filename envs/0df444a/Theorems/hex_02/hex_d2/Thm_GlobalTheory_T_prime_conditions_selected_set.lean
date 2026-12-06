-- Prove2me | Theorems.hex_02.hex_d2.Thm_GlobalTheory_T_prime_conditions_selected_set
-- name    : GlobalTheory.T.prime_conditions_selected_set
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:37:33.412491+00:00
-- url     : https://prove2.me/theorems/02d25a69-11d8-534c-98f4-610b7b12f354
-- title:
--   T: prime conditions selected set
-- statement:
--   The T construction uses the prime conditions selected set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeConditionsSelectedSet.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeConditionsSelectedSet.lean#L7-L29

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeConditionsSelectedSet
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical

theorem GlobalTheory.T.prime_conditions_selected_set : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)), X.Ok → Pr.Ok → IsSel X sel → (∀ i, Pr.g i ∈ S) → (∀ v, Pr.T v ∈ S) → (∀ P : rowSG Pr sel mu, (qOf P.1).Prime ∧ ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2) ∧ Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)) ∧ ∀ u : Pr.Word, Disjoint (Pr.vT u) (rowSG Pr sel mu) ∧ ∀ P ∈ Sall sel mu u, conjPrime₂ P ∉ Sall sel mu u := by sorry
