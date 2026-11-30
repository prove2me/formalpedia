-- Prove2me | Theorems.hex_33.hex_fa.Thm_GL2QFT_Circuits_excOffer_shuffle_uniform
-- name    : GL2QFT.Circuits.excOffer_shuffle_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:54:30.53083+00:00
-- url     : https://prove2.me/theorems/33faeeda-c8e9-52f9-9471-140423a4884e
-- title:
--   Uniform gate compilation of the exceptional integer-label shuffle
-- statement:
--   Compile the fixed two-register arithmetic permutation on the entire suffix, coherently in the central exponent $\gamma$. Its forward map unpacks a representation tag and cyclic rank. Its backward map reads the rank directly from the physical row's exponent words. Each update XORs its result into a separate register and the final bit records acceptance.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5, exceptional correction. The cyclic-distance sampler, rank inverse, and two-register reversible exchange implement the exceptional packet on the published GL2QFT representation codes.

import Definitions.hex_ae.hex_c1.Def_GL2QFT_Circuits_ExceptionalShuffle

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms

theorem GL2QFT.Circuits.excOffer_shuffle_uniform (b : Bool) :
    Offers.Implements (fun D γ => permMat (Offers.shuffle D γ b)) := by sorry
