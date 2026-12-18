-- Prove2me | Theorems.hex_3b.hex_24.Thm_NestedCollisionTS_corollary_4_4
-- name    : NestedCollisionTS.corollary_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:08:09.087056+00:00
-- url     : https://prove2.me/theorems/3b2473e4-104e-516b-9403-b64343a0c526
-- title:
--   Corollary 4.4 — a quantum random oracle is perfectly simulated with the compressed phase oracle
-- statement:
--   **Corollary 4.4** (arXiv:2602.23763v3, p. 17). Any quantum algorithm $\mathcal A$ with a quantum random oracle can be perfectly simulated by an algorithm $\mathcal B$ with a compressed phase oracle.
--
--   Lean: $\mathcal A$ queries a uniformly random $H$ by $\mathsf{StO}$. $\mathcal B$ has the same initial state and the unitaries `phaseSim` of $\mathcal A$. Since $\mathsf{StO}=V\,\mathsf{PhO}\,V$, these are $U_TV$, $VU_iV$ and $VU_0$, which absorb $V$ into $\mathcal A$'s unitaries. $\mathcal B$ queries $\mathsf{CPhO}$ from the empty database. For every $r$, the probability that the measurement of $R$ gives $r$ is the same for both.
--
--   Differences from the source:
--   - generalization: "can be perfectly simulated by another algorithm ℬ" (existential) → ℬ is the explicit simulator of p. 17 (`phaseSim`); the output distributions are equal; reason: the existential statement follows by taking this ℬ (it exists: its unitaries are products of unitaries); an unrestricted existential would be met by an ℬ that prepares the output distribution without queries
--   - generalization: initial state |0⟩ of XUWR (p. 17) → any initial unit vector of XUWR; reason: contains the paper's case
--   - encoding: quantum random oracle (oracle register in uniform superposition) → uniform average over the classical function H queried by StO; reason: equivalent by Lemma 4.1 (quoted)
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Corollary 4.4, p. 17

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Corollary 4.4** (arXiv:2602.23763v3, p. 17). Any quantum algorithm `𝒜` equipped with a
quantum random oracle can be perfectly simulated by another algorithm `ℬ` equipped with a
compressed phase oracle.

Stated with the paper's simulator (p. 17): `𝒜` is `U_T · StO · U_{T-1} ⋯ StO · U_0` with a uniformly
random `H : [M] → [2^k]` queried by `StO`; `ℬ` has the same initial state and the unitaries of
`UAlg.phaseSim` (`StO = V · PhO · V` with `V` the Hadamard transform of the answer register, so
`ℬ` is `𝒜` with `V` absorbed into its unitaries) and queries `CPhO` from the empty database. The
output distributions (measurement of `R`) coincide. Such a `ℬ` exists (the `phaseSim` matrices
are products of unitaries). -/
theorem corollary_4_4 {M W R : Type} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] {k T : ℕ} (A B : UAlg M W R k T) (hB : B.U = A.phaseSim)
    (hφ : B.φ0 = A.φ0) (r : R) :
    A.randomOracleOut (some : M → Option M) r =
      outProb (B.final (cPhO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => none))
        r := by sorry

end NestedCollisionTS
