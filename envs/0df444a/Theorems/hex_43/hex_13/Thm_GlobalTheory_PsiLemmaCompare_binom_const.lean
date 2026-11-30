-- Prove2me | Theorems.hex_43.hex_13.Thm_GlobalTheory_PsiLemmaCompare_binom_const
-- name    : GlobalTheory.PsiLemmaCompare.binom_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:07:21.752889+00:00
-- url     : https://prove2.me/theorems/431333a1-84d4-585a-b2d4-5fe412e0f496
-- title:
--   Psi Lemma Compare: binom const
-- statement:
--   The Psi Lemma Compare construction uses the binom const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L190-L193

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]

theorem GlobalTheory.PsiLemmaCompare.binom_const (t : ℤ_[l]) : PowerSeries.constantCoeff (FrobeniusBinomialReduction.binomPow k l t - 1) = 0 := by sorry
