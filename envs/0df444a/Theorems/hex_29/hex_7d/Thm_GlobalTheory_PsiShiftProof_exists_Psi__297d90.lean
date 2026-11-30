-- Prove2me | Theorems.hex_29.hex_7d.Thm_GlobalTheory_PsiShiftProof_exists_Psi__297d90
-- name    : GlobalTheory.PsiShiftProof.exists_Psi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:50:28.183557+00:00
-- url     : https://prove2.me/theorems/297d9000-c6ae-4617-8ffc-bf147df0172e
-- title:
--   Psi Shift Proof: exists Psi
-- statement:
--   The Psi Shift Proof construction uses the exists Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullBasis.lean#L179-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullBasis.lean#L179-L195

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V]
omit [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V]

theorem GlobalTheory.PsiShiftProof.exists_Psi [FiniteDimensional k⸨X⸩ V] {σ : k⸨X⸩ →ₐ[k] k⸨X⸩} {f : V →ₗ[k] V} (hf : Semi σ f)
    (ht : Submodule.span k⸨X⸩ (Set.range f) = ⊤) (ψ : k⸨X⸩ →ₗ[k] k⸨X⸩) (hψ : ∀ a x, ψ (σ a * x) = a * ψ x) :
    ∃ Ψ : V →ₗ[k] V, ∀ (a : k⸨X⸩) (x : V), Ψ (a • f x) = ψ a • x := by sorry
