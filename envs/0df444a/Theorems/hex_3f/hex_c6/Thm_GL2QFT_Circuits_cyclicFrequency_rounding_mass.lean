-- Prove2me | Theorems.hex_3f.hex_c6.Thm_GL2QFT_Circuits_cyclicFrequency_rounding_mass
-- name    : GL2QFT.Circuits.cyclicFrequency_rounding_mass
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T06:12:32.406012+00:00
-- url     : https://prove2.me/theorems/3fc688a9-380b-5f85-85cc-2650c17d8491
-- title:
--   A uniform finite-clock bound for modular nearest-residue decoding
-- statement:
--   For any positive $N,M$ and any cyclic Fourier frequency $x$, the $M$-point phase-estimation clock decodes $x$ with probability at least $1-N^2/M$. The decoder rounds $Ny/M$ and takes its residue modulo $N$, including the boundary between the first and last bins.
-- source:
--   R. Cleve and J. Watrous, Fast parallel circuits for the quantum Fourier transform, arXiv:quant-ph/0006004, Section 7.1; A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026. Positive Fourier convention as in Quantum Fourier transform toolbox, arXiv:2608.28573.

import Definitions.hex_6f.hex_27.Def_GL2QFT_Circuits_CyclicFrequency
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency QAlgorithms

theorem GL2QFT.Circuits.cyclicFrequency_rounding_mass (N M : ℕ) [NeZero N] [NeZero M] (x : ZMod N) :
    1-(N:ℝ)^2/M ≤ success N M x := by sorry
