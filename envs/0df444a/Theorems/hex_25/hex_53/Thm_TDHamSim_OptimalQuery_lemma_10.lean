-- Prove2me | Theorems.hex_25.hex_53.Thm_TDHamSim_OptimalQuery_lemma_10
-- name    : TDHamSim.OptimalQuery.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:13.143599+00:00
-- url     : https://prove2.me/theorems/25535d53-9a37-536c-af42-605efb532a51
-- title:
--   Lemma 10 — the continuous-register operator R = [[D, C₀],[B, A₀]] of (65)-(66) is unitary and oracle-independent
-- statement:
--   For $\alpha>0$ and $T>0$, the operator $R=\begin{pmatrix}D&C_0\\B&A_0\end{pmatrix}$ of (65)–(66) on $\mathcal H_S\oplus L^2([0,T];\mathcal H_A\otimes\mathcal H_S)$ is unitary. Here $D=e^{-\alpha T}I$, $B\psi=\sqrt{2\alpha}e^{-\alpha t}|0\rangle_A\psi$, $C_0f=-i\sqrt{2\alpha}\int_0^Te^{-\alpha(T-s)}\langle0|_Af(s)ds$, and $A_0=iI-2i\alpha\widehat\Pi_0(K_0\otimes I)\widehat\Pi_0$ with the Volterra operator $K_0$ of kernel $e^{-\alpha(t-s)}\mathbf 1_{s<t}$. Unitary means that $R$ is a linear isometric bijection of the Hilbert direct sum. $R$ is built from $a,n,\alpha,T$ only and takes no oracle argument.
--
--   Differences from the source:
--   - encoding: n-qubit system S, a-qubit ancilla A, time register T, operator (spectral) norms → bit-string bases Bits n, Bits a, Fin J, finite coordinate matrices Mat and vectors Ket, spectral norm opNorm (the published TDHamSim.QueryOptimal model); reason: a change of coordinates covering every source instance
--   - encoding: H_priv = L²([0,T]) ⊗ H_A ⊗ H_S with generalized time kets |t⟩_T → the Bochner space L²([0,T]; Ket (Bits a × Bits n)) (MeasureTheory.Lp, measure volume restricted to [0,T]); operators written on representatives and returned to L² by ofFun; reason: the standard identification L²([0,T]) ⊗ K ≅ L²([0,T]; K); every function built is square integrable, so ofFun never takes its 0 branch
--   - encoding: "R is unitary" → ∃ e : WithLp 2 (H_S × H_priv) ≃ₗᵢ[ℂ] WithLp 2 (H_S × H_priv) with e x = R x for all x; reason: a unitary on a Hilbert space is a surjective linear isometry
--   - encoding: "is independent of the Hamiltonian oracle" → a property of the definition: contR takes no oracle argument; reason: R is built from a, n, α, T only, so the clause holds by construction and is not a separate conjunct
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Lemma 10, p. 32

import Definitions.hex_07.hex_03.Def_TDHamSim_OptimalQuery_Continuous

open scoped Matrix.Norms.L2Operator

namespace TDHamSim.OptimalQuery

open TDHamSim.QueryOptimal TDHamSim.OptimalQuery.Continuous

/-- Lemma 10 (Unitarity of R), arXiv:2608.06094v1, p. 32: the oracle-independent operator
`R = [[D, C₀], [B, A₀]]` of (65)–(66) on `H_S ⊕ L²([0,T]; H_A ⊗ H_S)` is unitary: it is a linear
isometric bijection of the Hilbert direct sum. -/
theorem lemma_10 (a n : ℕ) (α T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    ∃ e : WithLp 2 (Ket (Bits n) × L2 a n T) ≃ₗᵢ[ℂ] WithLp 2 (Ket (Bits n) × L2 a n T),
      ∀ x, e x = WithLp.toLp 2 (contR a n α T (WithLp.ofLp x)) := by sorry

end TDHamSim.OptimalQuery
