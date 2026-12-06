-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.summable_decay
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:43.49154+00:00
-- url     : https://prove2.me/submissions/4924b13e-a7b2-4bc4-b191-4f060b577053

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_a7.hex_da.Thm_GlobalTheory_IntegralFinAdele_integral_finiteAdele_properties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (hf : ∀ N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖f z‖ ≤ C)
    {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) :
    Summable fun ξ : κ → F => pureA F f g (fun i => algebraMap F (AF F) (ξ i)) := by
  simp only [pureA_algebraMap]
  obtain ⟨B, hB⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2
  obtain ⟨N, hN, hK⟩ := exists_nat_mul_integral_of_isCompact F hg.2.isCompact
  haveI := discreteTopology_denomLattice F κ hN
  have hs : Summable fun z : denomLattice F κ N => ‖f z‖ := by
    obtain ⟨C, hC⟩ := hf (Module.finrank ℤ (denomLattice F κ N) + 1)
    refine Summable.of_norm_bounded_eventually
      ((ZLattice.summable_norm_pow_inv _ _ (Nat.lt_succ_self _)).mul_left C) ?_
    refine (Set.finite_singleton (0 : denomLattice F κ N)).subset fun z hz => ?_
    by_contra h0
    apply hz
    show ‖‖f z‖‖ ≤ C * ‖z‖⁻¹ ^ _
    rw [norm_norm, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (norm_pos_iff.2 h0) _), mul_comm]
    exact hC z
  let S : Set (κ → F) := {ξ | (fun i => mixedEmbedding F (ξ i)) ∈ denomLattice F κ N}
  refine ((Subtype.val_injective (p := fun ξ => ξ ∈ S)).summable_iff ?_).1 ?_
  · intro ξ hξ
    refine mul_eq_zero_of_right _ ?_
    by_contra h0
    apply hξ
    refine ⟨⟨ξ, fun i => ?_⟩, rfl⟩
    obtain ⟨y, hy⟩ := (IntegralFinAdele.integral_finiteAdele_properties F).2.2.2.1 ((N : F) * ξ i) fun v => by
      rw [map_mul, map_natCast]
      exact hK _ (subset_tsupport _ h0) i v
    refine ⟨y, ?_⟩
    have h2 := congrArg (mixedEmbedding F) hy
    rw [← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at h2
    exact h2.symm
  · let j : S → denomLattice F κ N := fun ξ => ⟨_, ξ.2⟩
    have hj : Function.Injective j := fun a b h => Subtype.ext (funext fun i =>
      mixedEmbedding_injective F (congrFun (congrArg Subtype.val h) i))
    refine Summable.of_norm_bounded ((hs.comp_injective hj).mul_right B) fun ξ => ?_
    rw [Function.comp_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
