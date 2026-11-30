-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FieldAut.action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:48.829158+00:00
-- url     : https://prove2.me/submissions/c115a0ca-e468-4e7f-aad6-940a58cdb490

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharacters
import Theorems.hex_4d.hex_1c.Thm_GlobalTheory_CompanionTheory_FieldAut_isIrr_comp
import Theorems.hex_83.hex_bb.Thm_GlobalTheory_CompanionTheory_FieldAut_mapRange_zOf
import Theorems.hex_40.hex_35.Thm_GlobalTheory_CompanionTheory_FieldAut_ip_comp
import Theorems.hex_b7.hex_21.Thm_GlobalTheory_CompanionTheory_FieldAut_hcL_map
import Theorems.hex_ea.hex_07.Thm_GlobalTheory_CompanionTheory_FieldAut_isCusp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.FieldAut
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (σ : ℂ ≃+* ℂ), (∀ (G : Type) [Group G] [Fintype G] (χ : G → ℂ), (IsIrr χ → IsIrr (σ ∘ χ)) ∧ (zOf χ).coeff.mapRange σ (map_zero σ) = (zOf (σ ∘ χ)).coeff ∧ ∀ β, ip (σ ∘ χ) (σ ∘ β) = σ (ip χ β)) ∧ (∀ (L : List (Pc g)) (n : ℕ), hcL (L.map fun p => (⟨p.1, σ ∘ p.2⟩ : Pc g)) n = σ ∘ hcL L n) ∧ ∀ (d : ℕ) (χ : Gn g d → ℂ), IsCusp χ → IsCusp (σ ∘ χ) := by
  intro g _ σ
  exact ⟨fun G _ _ χ => ⟨GlobalTheory.CompanionTheory.FieldAut.isIrr_comp σ, GlobalTheory.CompanionTheory.FieldAut.mapRange_zOf σ χ,
    GlobalTheory.CompanionTheory.FieldAut.ip_comp σ χ⟩, fun L n => GlobalTheory.CompanionTheory.FieldAut.hcL_map σ L n,
    fun d χ h => GlobalTheory.CompanionTheory.FieldAut.isCusp_comp σ h⟩
end GlobalTheory.CompanionTheory.FieldAut
