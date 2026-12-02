-- Prove2me | solution 1 for KKP.bridgeGraph_ordered_excess
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:06:36.308963+00:00
-- url     : https://prove2.me/submissions/954faa01-15a5-4331-8b98-5db16798a99f

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_67.hex_e9.Thm_KKP_bridgeGraph_spectral_excess
public import Theorems.hex_64.hex_86.Thm_KKP_bridgeGraph_noncomplete
public import Theorems.hex_3e.hex_bd.Thm_KKPSpectral_BN_F_adjMatrix_eq


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) <
      BN.lambda1 (bridgeGraph s) ^ 2 + BN.lambda2 (bridgeGraph s) ^ 2 := by
  have h := bridgeGraph_spectral_excess s hs
  rwa [BN.F_adjMatrix_eq (bridgeGraph s) (bridgeGraph_noncomplete s hs)] at h
end KKP
