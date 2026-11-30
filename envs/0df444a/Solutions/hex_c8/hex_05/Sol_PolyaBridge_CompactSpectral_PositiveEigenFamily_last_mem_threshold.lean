-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.last_mem_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:51.477102+00:00
-- url     : https://prove2.me/submissions/706161ca-d976-43f2-b623-56c1ccf68d81

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
public import Theorems.hex_05.hex_40.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_value_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {j : ℕ}
namespace PolyaBridge.CompactSpectral.PositiveEigenFamily
theorem _root_.solution (f : PositiveEigenFamily T j) (hj : 0 < j) :
    f.values (j - 1) ∈ SpectralThreshold T j := by
  refine ⟨f.positive (j - 1) (by omega),
    (fun i : Fin j => f.vectors i), f.orthonormal,
    (fun i : Fin j => f.values i), ?_⟩
  intro i
  exact ⟨f.eigenvector i i.isLt, f.value_le i.isLt (by omega) (by omega)⟩
end PolyaBridge.CompactSpectral.PositiveEigenFamily
