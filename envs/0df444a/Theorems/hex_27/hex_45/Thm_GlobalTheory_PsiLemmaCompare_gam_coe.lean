-- Prove2me | Theorems.hex_27.hex_45.Thm_GlobalTheory_PsiLemmaCompare_gam_coe
-- name    : GlobalTheory.PsiLemmaCompare.gam_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:10:49.914567+00:00
-- url     : https://prove2.me/theorems/2745795e-07f9-4618-ada2-7c4bcdf14daf
-- title:
--   Psi Lemma Compare: gam coe
-- statement:
--   The Psi Lemma Compare construction uses the gam coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L212-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L212-L213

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

theorem GlobalTheory.PsiLemmaCompare.gam_coe (b : k⟦X⟧) : FrobeniusBinomialReduction.gamπ k l (b : k⸨X⸩) = ((OnePlusPowerCharacters.gammaPi k l b : k⟦X⟧) : k⸨X⸩) := by sorry
