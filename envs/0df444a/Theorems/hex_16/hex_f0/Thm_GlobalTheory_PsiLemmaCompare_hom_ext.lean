-- Prove2me | Theorems.hex_16.hex_f0.Thm_GlobalTheory_PsiLemmaCompare_hom_ext
-- name    : GlobalTheory.PsiLemmaCompare.hom_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:08:23.575338+00:00
-- url     : https://prove2.me/theorems/16f06844-9811-4b58-bacc-dbbd27dd47d4
-- title:
--   Psi Lemma Compare: hom ext
-- statement:
--   The Psi Lemma Compare construction uses the hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L54-L55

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
variable {k : Type} [Field k]

theorem GlobalTheory.PsiLemmaCompare.hom_ext {F G : k⸨X⸩ →+* k⸨X⸩} (h : ∀ a : k⟦X⟧, F (a : k⸨X⸩) = G (a : k⸨X⸩)) : F = G := by sorry
