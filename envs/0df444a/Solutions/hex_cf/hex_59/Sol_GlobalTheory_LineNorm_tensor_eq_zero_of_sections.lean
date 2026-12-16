-- Prove2me | solution 1 for GlobalTheory.LineNorm.tensor_eq_zero_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:28:58.518307+00:00
-- url     : https://prove2.me/submissions/9523b1e7-2768-469a-972d-3dba91313d51

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_66.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvalEqOfMultiplicativeOnPoints
import Definitions.hex_37.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharacterCocycleDescent
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LineNorm
theorem _root_.solution {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Module.Free R B]
    (inj : ∀ b : B, (∀ σ : B →ₐ[R] R, σ b = 0) → b = 0) (s : B ⊗[R] B)
    (h : ∀ σ τ : B →ₐ[R] R, Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _) s = 0) : s = 0 := by
  classical
  let 𝒞 := Module.Free.chooseBasis R B
  obtain ⟨b, rfl⟩ := TensorProduct.eq_repr_basis_right 𝒞 s
  have hb : ∀ σ : B →ₐ[R] R, ∀ i, σ (b i) = 0 := by
    intro σ
    have ht : Finsupp.linearCombination R 𝒞 (b.mapRange σ (map_zero σ)) = 0 := by
      apply inj
      intro τ
      have := h σ τ
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      simp only [Finsupp.sum, map_sum, Algebra.TensorProduct.lift_tmul] at this ⊢
      simpa [map_smul, smul_eq_mul] using this
    intro i
    have := congrArg (fun x => 𝒞.repr x i) ht
    simpa using this
  have hb0 : b = 0 := by
    ext i
    exact inj _ (fun σ => hb σ i)
  simp [hb0]
