-- Prove2me | solution 1 for PositivityTheory.RL.Up.exists_co
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:06.082262+00:00
-- url     : https://prove2.me/submissions/c2b3a387-11c3-44ad-af81-50468f2152d3

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Theorems.hex_7b.hex_98.Thm_PositivityTheory_RL_Fock_trB_apply
import Theorems.hex_b0.hex_cc.Thm_PositivityTheory_RL_Up_trace_nondeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable (F κ)
theorem solution : ∃ n : ℕ, Nonempty (Co F κ (Fin n)) := by
  let e1 := toEuclidean (E := κ → mixedEmbedding.mixedSpace F)
  let L : (κ → mixedEmbedding.mixedSpace F) →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (κ → mixedEmbedding.mixedSpace F))) :=
    (InnerProductSpace.toDual ℝ _).symm.toLinearEquiv.toLinearMap ∘ₗ
      ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip (e1.symm : _ →L[ℝ] _)).toLinearMap ∘ₗ (-Fock.trB F κ)
  have hL : ∀ x y, ⟪L y, e1 x⟫ = -Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (∑ i, x i * y i) := fun x y => by
    simp [L, Fock.trB_apply]
  have hi : Function.Injective L := (injective_iff_map_eq_zero _).2 fun y hy => trace_nondeg y fun x => by
    have := hL x y
    rw [hy, inner_zero_left, eq_comm, neg_eq_zero] at this
    rw [dotProduct_comm]
    exact this
  exact ⟨_, ⟨⟨e1, LinearEquiv.ofBijective L ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).1 hi⟩, hL⟩⟩⟩
