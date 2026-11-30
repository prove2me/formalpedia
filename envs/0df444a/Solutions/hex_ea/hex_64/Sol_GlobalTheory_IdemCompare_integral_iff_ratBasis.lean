-- Prove2me | solution 1 for GlobalTheory.IdemCompare.integral_iff_ratBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:06.564309+00:00
-- url     : https://prove2.me/submissions/2e9e1f94-499c-44f3-b858-a28f8af72685

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_9f.hex_39.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralPartDecomposition_ratBasis_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι ℚ E) :
    ((∀ i, IsIntegral ℤ (b i)) ∧ ∀ x : 𝓞 E, ∃ c : ι → ℤ, (x : E) = ∑ i, (c i : ℚ) • b i) ↔
      ∃ c : Basis ι ℤ (𝓞 E), ratBasis c = b := by
  constructor
  · rintro ⟨h1, h2⟩
    let v : ι → 𝓞 E := fun i => ⟨b i, h1 i⟩
    have hli : LinearIndependent ℤ v := by
      have : LinearIndependent ℤ (fun i => b i) := b.linearIndependent.restrict_scalars' ℤ
      exact LinearIndependent.of_comp (IsScalarTower.toAlgHom ℤ (𝓞 E) E).toLinearMap this
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
      intro x _
      obtain ⟨c, hc⟩ := h2 x
      have : x = ∑ i, c i • v i := by
        apply NumberField.RingOfIntegers.ext
        rw [hc]
        simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
        rfl
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨Basis.mk hli hsp, ?_⟩
    ext i
    rw [ratBasis_apply, Basis.mk_apply]
    rfl
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => ?_, fun x => ⟨c.repr x, ?_⟩⟩
    · rw [ratBasis_apply]; exact (c i).isIntegral_coe
    · conv_lhs => rw [← c.sum_repr x]
      simp [ratBasis_apply, Int.cast_smul_eq_zsmul]
end GlobalTheory.IdemCompare
