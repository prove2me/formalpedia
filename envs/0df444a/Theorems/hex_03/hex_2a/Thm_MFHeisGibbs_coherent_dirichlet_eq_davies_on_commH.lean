-- Prove2me | Theorems.hex_03.hex_2a.Thm_MFHeisGibbs_coherent_dirichlet_eq_davies_on_commH
-- name    : MFHeisGibbs.coherent_dirichlet_eq_davies_on_commH
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T00:49:59.188044+00:00
-- url     : https://prove2.me/theorems/032aa992-9ff0-5b45-a234-beeaf857f4d4
-- title:
--   Coherent and Davies Dirichlet forms agree on observables commuting with the Hamiltonian
-- statement:
--   For the mean-field Heisenberg Hamiltonian $H_n$, let $L_C$ and $L_D$ be the coherent and Davies generators with the same filter and inverse temperature. If $XH_n=H_nX$, then the two Dirichlet forms have the same value at $X$. Cross terms between distinct Bohr frequencies vanish in the Gibbs inner product. The finite-frequency identity holds for every filter $f:\mathbb R\to\mathbb C$.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, arXiv:2610.06818, Proposition 1, comparison on the Hamiltonian commutant.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS

namespace MFHeisGibbs
theorem coherent_dirichlet_eq_davies_on_commH {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (X : Op n) (hx : X ∈ commH n) :
    dirichlet β (LC β f n) X = dirichlet β (LD β f n) X := by sorry
end MFHeisGibbs
