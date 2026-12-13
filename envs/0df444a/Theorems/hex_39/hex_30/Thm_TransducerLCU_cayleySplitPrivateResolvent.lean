-- Prove2me | Theorems.hex_39.hex_30.Thm_TransducerLCU_cayleySplitPrivateResolvent
-- name    : TransducerLCU.cayleySplitPrivateResolvent
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T13:10:38.848963+00:00
-- url     : https://prove2.me/theorems/39303456-cb0e-5578-8a59-b20602f4f274
-- title:
--   Private resolvent of the Cayley clock
-- statement:
--   With Hermitian unitary query branches and maximum slot count $C_{\max}\ge1$, the split Cayley clock has an invertible private residual operator $I-T$ with $\|(I-T)^{-1}\|\le6C_{\max}$. The bound applies to any unitary index preparation and uses neither a probability distribution nor the signal matrices. This is the private inverse estimate of Theorem 4.1.
-- source:
--   Auxiliary construction for arXiv:2609.40073v1, Sec. 4.1 and Assumption 2.1.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.cayleySplitPrivateResolvent
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (hC : 1 ≤ D.Cmax)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ)
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ)
    (hHerm : ∀ j, (D.U P j)ᴴ = D.U P j) :
    let S := cayleySplit D i0 sig0 Up P
    IsUnit (1 - tBlock S) ∧ resolventNorm S ≤ 6 * D.Cmax := by sorry
