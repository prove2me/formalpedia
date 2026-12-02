-- Prove2me | solution 1 for KKP.bridgeGraph_spectral_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:03:54.523449+00:00
-- url     : https://prove2.me/submissions/f3906d1e-3b9f-48e1-88cf-c9ba11cce0eb

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_24.hex_0e.Thm_KKP_witnessPlane_orthonormal
public import Theorems.hex_8c.hex_16.Thm_KKP_witnessPlane_compression
public import Theorems.hex_18.hex_16.Thm_KKP_compressionOffDiagonal_sq
public import Theorems.hex_08.hex_b8.Thm_KKP_witnessPlane_compression_posSemidef
public import Theorems.hex_11.hex_b0.Thm_KKPSpectral_BN_inner_self
public import Theorems.hex_02.hex_f3.Thm_KKP_positive_compression_le


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    4 * (s : ℝ) ^ 2 + ((114 * (s : ℝ) - 6) / (37 * (s : ℝ) - 1)) ^ 2 +
      6 / (37 * (s : ℝ) - 1) ≤ BN.F ((bridgeGraph s).isHermitian_adjMatrix ℝ) := by
  have h := positive_compression_le ((bridgeGraph s).adjMatrix ℝ)
    ((bridgeGraph s).isHermitian_adjMatrix ℝ) (witnessPlane s)
    (witnessPlane_orthonormal s hs) (witnessPlane_compression_posSemidef s hs)
  rw [witnessPlane_compression s hs, BN.inner_self] at h
  norm_num [Fin.sum_univ_two] at h
  rw [compressionOffDiagonal_sq s hs] at h
  convert h using 1 <;> ring
end KKP
