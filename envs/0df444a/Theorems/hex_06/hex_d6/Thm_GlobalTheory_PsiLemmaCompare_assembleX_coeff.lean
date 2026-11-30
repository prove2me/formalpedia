-- Prove2me | Theorems.hex_06.hex_d6.Thm_GlobalTheory_PsiLemmaCompare_assembleX_coeff
-- name    : GlobalTheory.PsiLemmaCompare.assembleX_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:10:35.990458+00:00
-- url     : https://prove2.me/theorems/06d69311-c5b3-420c-a2d9-949145c8e2b9
-- title:
--   Psi Lemma Compare: assemble X coeff
-- statement:
--   The Psi Lemma Compare construction uses the assemble X coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L110-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L110-L128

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

theorem GlobalTheory.PsiLemmaCompare.assembleX_coeff (y : Fin l → k⸨X⸩) (q : ℤ) (j : Fin l) :
    (assembleX k l y).coeff (l * q + (j : ℕ)) = (y j).coeff q := by sorry
