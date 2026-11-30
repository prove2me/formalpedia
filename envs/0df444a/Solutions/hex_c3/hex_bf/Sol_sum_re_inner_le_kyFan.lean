-- Prove2me | solution 1 for sum_re_inner_le_kyFan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:46.532993+00:00
-- url     : https://prove2.me/submissions/f24bf26a-1f24-4ab8-8190-d8c5621fd7bc

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_e0.hex_8f.Thm_kyFan_ne_top

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {A : E →L[ℂ] E} (hA : ∀ x, 0 ≤ RCLike.re ⟪x, A x⟫_ℂ)
    {ι : Type*} {u : ι → E} (hu : Orthonormal ℂ u) (J : Finset ι) :
    ∑ k ∈ J, RCLike.re ⟪u k, A (u k)⟫_ℂ ≤ (kyFan J.card A).toReal := by
  classical
  set v : Fin J.card → E := fun i => u (J.equivFin.symm i)
  have hv : Orthonormal ℂ v := hu.comp _ (fun a b h =>
    J.equivFin.symm.injective (Subtype.ext h))
  have hsum : ∑ k ∈ J, RCLike.re ⟪u k, A (u k)⟫_ℂ = ∑ i, RCLike.re ⟪v i, A (v i)⟫_ℂ := by
    rw [← Finset.sum_coe_sort J]
    exact (Equiv.sum_comp J.equivFin.symm (fun k : J => RCLike.re ⟪u k, A (u k)⟫_ℂ)).symm
  have hdiag : diagSum A v = ENNReal.ofReal (∑ i, RCLike.re ⟪v i, A (v i)⟫_ℂ) := by
    unfold diagSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hA _)]
  have hle : diagSum A v ≤ kyFan J.card A :=
    le_iSup_of_le J.card (le_iSup_of_le le_rfl (le_iSup_of_le v (le_iSup_of_le hv le_rfl)))
  rw [hsum]
  rw [hdiag] at hle
  have := ENNReal.toReal_mono (kyFan_ne_top _ _) hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hA _)] at this
