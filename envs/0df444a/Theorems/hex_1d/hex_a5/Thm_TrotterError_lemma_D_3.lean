-- Prove2me | Theorems.hex_1d.hex_a5.Thm_TrotterError_lemma_D_3
-- name    : TrotterError.lemma_D_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:47.795583+00:00
-- url     : https://prove2.me/theorems/1da58dbc-5ae1-5968-9772-b35abba4c556
-- title:
--   Lemma D.3 — commutation rules (199) of hopping and number operators for any CAR family
-- statement:
--   Let $A_1,\dots,A_n$ satisfy the canonical anticommutation relations on a finite-dimensional space and $N_l=A_l^\dagger A_l$. For all $j,k,l,m$:
--   $[A_j^\dagger A_k,A_l^\dagger A_m]=\delta_{kl}A_j^\dagger A_m-\delta_{jm}A_l^\dagger A_k$; $[A_j^\dagger A_k,N_l]=\delta_{kl}A_j^\dagger A_l-\delta_{jl}A_l^\dagger A_k$; $[A_j^\dagger A_k,N_lN_m]=(\delta_{kl}A_j^\dagger A_l-\delta_{jl}A_l^\dagger A_k)N_m+N_l(\delta_{km}A_j^\dagger A_m-\delta_{jm}A_m^\dagger A_k)$.
--
--   Differences from the source:
--   - generalization: second-quantized creation/annihilation operators of the electronic-structure model → any family A_1, …, A_n of matrices satisfying {A_j, A_k†} = δ_jk I and {A_j, A_k} = 0; reason: the paper's fermionic operators are one such family; the proof uses only these relations
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Lemma D.3, p. 56

import Definitions.hex_25.hex_ea.Def_TrotterError_CAR

namespace TrotterError

/-- **Lemma D.3** (Commutation rules of second-quantized operators), arXiv:1912.08854v3, p. 56.
For fermionic annihilation operators `A_1, …, A_n` (canonical anticommutation relations) and
number operators `N_l = A_l† A_l`, for all `j, k, l, m` (199):
`[A_j†A_k, A_l†A_m] = δ_{kl} A_j†A_m − δ_{jm} A_l†A_k`,
`[A_j†A_k, N_l] = δ_{kl} A_j†A_l − δ_{jl} A_l†A_k`,
`[A_j†A_k, N_l N_m] = (δ_{kl} A_j†A_l − δ_{jl} A_l†A_k) N_m + N_l (δ_{km} A_j†A_m − δ_{jm} A_m†A_k)`. -/
theorem lemma_D_3 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (A : Fin n → Op ι)
    (hA : IsCAR A) (j k l m : Fin n) :
    comm (hopOp A j k) (hopOp A l m) =
        (if k = l then hopOp A j m else 0) - (if j = m then hopOp A l k else 0) ∧
      comm (hopOp A j k) (numOp A l) =
        (if k = l then hopOp A j l else 0) - (if j = l then hopOp A l k else 0) ∧
      comm (hopOp A j k) (numOp A l * numOp A m) =
        ((if k = l then hopOp A j l else 0) - (if j = l then hopOp A l k else 0)) * numOp A m +
          numOp A l * ((if k = m then hopOp A j m else 0) - (if j = m then hopOp A m k else 0)) := by sorry

end TrotterError
