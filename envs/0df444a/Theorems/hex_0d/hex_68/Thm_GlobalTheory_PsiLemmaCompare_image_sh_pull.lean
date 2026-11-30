-- Prove2me | Theorems.hex_0d.hex_68.Thm_GlobalTheory_PsiLemmaCompare_image_sh_pull
-- name    : GlobalTheory.PsiLemmaCompare.image_sh_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:10:21.649561+00:00
-- url     : https://prove2.me/theorems/0d68766a-2976-50a8-865a-157269c6a431
-- title:
--   Psi Lemma Compare: image sh pull
-- statement:
--   The Psi Lemma Compare construction uses the image sh pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L324-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L324-L351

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
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]

theorem GlobalTheory.PsiLemmaCompare.image_sh_pull (ψ : k⸨X⸩ →ₗ[k] k⸨X⸩) (f Ψ : V →ₗ[k] V) (a : ℤ)
    (h3 : ψ '' {x | ∃ b : k⟦X⟧, x = vv k ^ a * (b : k⸨X⸩)} = Set.range (fun b : k⟦X⟧ => (b : k⸨X⸩)))
    (h1 : ∀ (a : k⸨X⸩) (x : V), Ψ (a • f x) = ψ a • x) (M₀ : Submodule k⟦X⟧ V) :
    Ψ '' (sh a (pull f M₀) : Set V) = (M₀ : Set V) := by sorry
