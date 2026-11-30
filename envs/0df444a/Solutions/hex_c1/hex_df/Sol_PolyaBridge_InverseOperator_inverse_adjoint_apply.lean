-- Prove2me | solution 1 for PolyaBridge.InverseOperator.inverse_adjoint_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:59:01.315954+00:00
-- url     : https://prove2.me/submissions/a0c08a22-3c72-4985-83c9-f50ba8de5f8c

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_22.hex_88.Thm_PolyaBridge_InverseOperator_dense_domain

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
namespace PolyaBridge.InverseOperator
theorem _root_.solution (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K)
    (u : (operator K).adjoint.domain) : K ((operator K).adjoint u) = (u : H) := by
  apply ext_inner_right ℝ
  intro f
  calc
    ⟪K ((operator K).adjoint u), f⟫_ℝ = ⟪(operator K).adjoint u, K f⟫_ℝ := hKsym _ _
    _ = ⟪(u : H), f⟫_ℝ := by
      have h := LinearPMap.adjoint_isFormalAdjoint
        (hT := dense_domain K hKdense) u (domainVector K f)
      change ⟪(operator K).adjoint u, K f⟫_ℝ =
        ⟪(u : H), operator K (domainVector K f)⟫_ℝ at h
      rwa [apply_vector K hKinj] at h
end PolyaBridge.InverseOperator
