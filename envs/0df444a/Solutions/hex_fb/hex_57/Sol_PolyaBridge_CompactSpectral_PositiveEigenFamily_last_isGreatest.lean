-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.last_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:38.232466+00:00
-- url     : https://prove2.me/submissions/85da475d-ea5b-40a7-86ea-611c42626ba7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a4.hex_c0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_threshold_le_last
public import Theorems.hex_c8.hex_05.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_last_mem_threshold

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
    IsGreatest (SpectralThreshold T j) (f.values (j - 1)) :=
  ⟨f.last_mem_threshold hj, fun _ hs => f.threshold_le_last hj hs⟩
end PolyaBridge.CompactSpectral.PositiveEigenFamily
