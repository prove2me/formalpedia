-- Prove2me | solution 1 for PolyaBridge.CoerciveForm.eigenvector_iff_weak_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:51.939534+00:00
-- url     : https://prove2.me/submissions/6f2a68f5-3b73-462f-8761-567de5e57c78

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_27.hex_73.Thm_PolyaBridge_CoerciveForm_form_representation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.CoerciveForm
theorem _root_.solution (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (hJinj : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : V) (lam : ℝ) :
    (∃ hu : J u ∈ (associatedOperator J B hB).domain,
      associatedOperator J B hB ⟨J u, hu⟩ = lam • J u) ↔
      ∀ v : V, B u v = lam * ⟪J u, J v⟫_ℝ := by
  rw [form_representation J hJdense hJinj B hB u (lam • J u)]
  simp only [real_inner_smul_left]
end PolyaBridge.CoerciveForm
