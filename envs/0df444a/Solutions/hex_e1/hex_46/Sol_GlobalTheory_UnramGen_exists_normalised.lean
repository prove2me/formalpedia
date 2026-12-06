-- Prove2me | solution 1 for GlobalTheory.UnramGen.exists_normalised
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:13:10.191582+00:00
-- url     : https://prove2.me/submissions/0f76df9a-3c43-47ac-bec4-913042c8fc05

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_f3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDegree
import Definitions.hex_1c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusAndExponentModEq
import Definitions.hex_bf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsForallEqPowOfPowEqSelf
import Definitions.hex_34.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFix
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory GlobalTheory.UnramGen
theorem solution {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (I : Subgroup G) (F : G)
    (hF : (Subgroup.zpowers F ⊔ I).topologicalClosure = ⊤) (z : G → ℤ_[l]) (hc : Continuous z)
    (hadd : ∀ σ τ, z (σ * τ) = z σ + z τ) (hI : ∀ σ ∈ I, z σ = 0) (h0 : ∃ σ, z σ ≠ 0) :
    ∃ ν : G →* Multiplicative ℤ_[l], Continuous ν ∧ (∀ σ ∈ I, ν σ = 1) ∧
      ν F = Multiplicative.ofAdd 1 := by
  have h1 : z 1 = 0 := by simpa using hadd 1 1
  have hinv : ∀ σ, z σ⁻¹ = - z σ := by
    intro σ
    have h := hadd σ σ⁻¹
    rw [mul_inv_cancel, h1] at h
    linear_combination -h

  let H : Subgroup G :=
    { carrier := {σ | ‖z σ‖ ≤ ‖z F‖}
      mul_mem' := fun {a b} ha hb => by
        show ‖z (a * b)‖ ≤ ‖z F‖
        rw [hadd]
        exact (PadicInt.nonarchimedean _ _).trans (max_le ha hb)
      one_mem' := by
        show ‖z 1‖ ≤ ‖z F‖
        rw [h1, norm_zero]
        exact norm_nonneg _
      inv_mem' := fun {a} ha => by
        show ‖z a⁻¹‖ ≤ ‖z F‖
        rw [hinv, norm_neg]
        exact ha }
  have hHc : IsClosed (H : Set G) := isClosed_le (continuous_norm.comp hc) continuous_const
  have hsup : Subgroup.zpowers F ⊔ I ≤ H := by
    refine sup_le ((Subgroup.zpowers_le (H := H)).2 (show ‖z F‖ ≤ ‖z F‖ from le_rfl)) ?_
    intro σ hσ
    show ‖z σ‖ ≤ ‖z F‖
    rw [hI σ hσ, norm_zero]
    exact norm_nonneg _
  have hbound : ∀ σ, ‖z σ‖ ≤ ‖z F‖ := by
    intro σ
    have hle := Subgroup.topologicalClosure_minimal _ hsup hHc
    rw [hF] at hle
    exact hle (Subgroup.mem_top σ)
  have hF0 : z F ≠ 0 := by
    intro h
    obtain ⟨σ, hσ⟩ := h0
    apply hσ
    have := hbound σ
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hF0' : (z F : ℚ_[l]) ≠ 0 := fun h => hF0 (Subtype.ext (h.trans PadicInt.coe_zero.symm))

  let w : G → ℤ_[l] := fun σ => ⟨(z σ : ℚ_[l]) / (z F : ℚ_[l]), by
    rw [norm_div, PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt,
      div_le_one (norm_pos_iff.mpr hF0)]
    exact hbound σ⟩
  have hw : ∀ σ, (w σ : ℚ_[l]) = (z σ : ℚ_[l]) / (z F : ℚ_[l]) := fun _ => rfl
  have hwadd : ∀ σ τ, w (σ * τ) = w σ + w τ := by
    intro σ τ
    apply Subtype.ext
    show (w (σ * τ) : ℚ_[l]) = ((w σ + w τ : ℤ_[l]) : ℚ_[l])
    rw [PadicInt.coe_add, hw, hw, hw, hadd, PadicInt.coe_add, add_div]
  have hwc : Continuous w :=
    Continuous.subtype_mk ((continuous_subtype_val.comp hc).div_const _) _
  let ν : G →* Multiplicative ℤ_[l] :=
    MonoidHom.mk' (fun σ => Multiplicative.ofAdd (w σ)) (fun σ τ => by
      rw [hwadd]
      rfl)
  refine ⟨ν, continuous_ofAdd.comp hwc, ?_, ?_⟩
  · intro σ hσ
    show Multiplicative.ofAdd (w σ) = 1
    rw [ofAdd_eq_one]
    apply Subtype.ext
    show (w σ : ℚ_[l]) = ((0 : ℤ_[l]) : ℚ_[l])
    rw [hw, hI σ hσ]
    simp
  · show Multiplicative.ofAdd (w F) = Multiplicative.ofAdd 1
    congr 1
    apply Subtype.ext
    show (w F : ℚ_[l]) = ((1 : ℤ_[l]) : ℚ_[l])
    rw [hw, div_self hF0', PadicInt.coe_one]
