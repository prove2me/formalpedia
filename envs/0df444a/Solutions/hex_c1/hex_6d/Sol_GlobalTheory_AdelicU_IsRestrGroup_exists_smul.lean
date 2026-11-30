-- Prove2me | solution 1 for GlobalTheory.AdelicU.IsRestrGroup.exists_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:16.333987+00:00
-- url     : https://prove2.me/submissions/851dbb9c-f21c-4bf3-9836-59336790b01b

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Theorems.hex_f9.hex_be.Thm_GlobalTheory_AdelicU_cyl_eq_of_subset
import Theorems.hex_b9.hex_7e.Thm_GlobalTheory_AdelicU_prod_ite_eq
import Theorems.hex_70.hex_6b.Thm_GlobalTheory_AdelicU_IsRestrGroup_exists_const
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {G ι κ : Type} {H : ι → Type} {P : κ → Type} [Group G] [∀ i, Group (H i)] [∀ k, Group (P k)]
  (p : ∀ i, G →* H i) (q : ∀ k, G →* P k) (K : ∀ k, Subgroup (P k))
variable [TopologicalSpace G] [∀ i, TopologicalSpace (H i)] [∀ k, TopologicalSpace (P k)]
variable [Fintype ι] [MeasurableSpace G] [∀ i, MeasurableSpace (H i)] [∀ k, MeasurableSpace (P k)]
variable {p q K} {μi : ∀ i, Measure (H i)} {μf : ∀ k, Measure (P k)} {μ : Measure G}
variable [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, BorelSpace (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, T2Space (H i)]
  [∀ k, IsTopologicalGroup (P k)] [∀ k, BorelSpace (P k)] [∀ k, LocallyCompactSpace (P k)]
  [∀ k, SecondCountableTopology (P k)] [∀ k, T2Space (P k)]
omit [LocallyCompactSpace G] [SecondCountableTopology G]
namespace GlobalTheory.AdelicU
namespace IsRestrGroup
theorem _root_.solution (D : IsRestrGroup p q K) (hi : ∀ i, (μi i).IsHaarMeasure)
    (hf : ∀ k, (μf k).IsHaarMeasure) (h1 : ∀ᶠ k in cofinite, μf k (K k) = 1) (ν : Measure G) [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ IsRestrProd p q K μi μf (c • ν) := by
  classical
  choose c hc0 hc using D.exists_const μi μf ν
  have key : ∀ S S' : Finset κ, S ⊆ S' → (∀ k ∉ S, μf k (K k) = 1) → c S = c S' := fun S S' h hS => by
    obtain ⟨A, B, hA, hB, h0, ht⟩ := exists_box_pos μi μf S
    have e := hc S A B hA fun k _ => hB k
    rw [cyl_eq_of_subset p q K h, hc S' _ _ hA (fun k _ => by
      split_ifs; exacts [hB k, (D.isOpen_K k).measurableSet]), prod_ite_eq h hS] at e
    exact_mod_cast ((ENNReal.mul_left_inj h0 ht).1 e).symm
  obtain ⟨T, hT⟩ := exists_finset_vol_one h1
  refine ⟨(c T)⁻¹, inv_ne_zero (hc0 T), hi, hf, h1, .nnreal_smul _ (inv_ne_zero (hc0 T)), fun S hS A B hA hB => ?_⟩
  rw [Measure.smul_apply, hc S A B hA hB, key S _ Finset.subset_union_left hS, ← key T _ Finset.subset_union_right hT,
    ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ (hc0 T), ENNReal.coe_one, one_mul]
end IsRestrGroup
end GlobalTheory.AdelicU
