-- Prove2me | Theorems.hex_0e.hex_6c.Thm_GlobalTheory_PsiLemmaCompare_phiPi_coeff_mul
-- name    : GlobalTheory.PsiLemmaCompare.phiPi_coeff_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:08:56.912024+00:00
-- url     : https://prove2.me/theorems/0e6c96bb-88af-47ca-900c-06dec2d7b9d6
-- title:
--   Psi Lemma Compare: phi Pi coeff mul
-- statement:
--   The Psi Lemma Compare construction uses the phi Pi coeff mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L67-L70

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
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]

theorem GlobalTheory.PsiLemmaCompare.phiPi_coeff_mul (x : k⸨X⸩) (q : ℤ) : (OnePlusPowerCharacters.phiPi k l x).coeff (l * q) = x.coeff q := by sorry
