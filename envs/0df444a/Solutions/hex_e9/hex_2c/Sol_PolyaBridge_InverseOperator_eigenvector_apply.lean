-- Prove2me | solution 1 for PolyaBridge.InverseOperator.eigenvector_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:07:29.480438+00:00
-- url     : https://prove2.me/submissions/142df0e9-538a-4ffd-ae92-39d6a67ea561

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (μ : ℝ) (hμ : μ ≠ 0) (f : H) (hf : K f = μ • f) :
    operator K ⟨f, eigenvector_mem_domain K μ hμ f hf⟩ = μ⁻¹ • f := by
  have hv : (⟨f, eigenvector_mem_domain K μ hμ f hf⟩ : (operator K).domain) =
      domainVector K (μ⁻¹ • f) := by
    apply Subtype.ext
    change f = K (μ⁻¹ • f)
    rw [map_smul]
    change f = μ⁻¹ • K f
    rw [hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [hv]
  exact apply_vector K hKinj _
end PolyaBridge.InverseOperator
