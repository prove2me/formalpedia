-- Prove2me | Theorems.hex_13.hex_37.Thm_CoherentQLDPC_lemma_8
-- name    : CoherentQLDPC.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:38.401972+00:00
-- url     : https://prove2.me/theorems/133749b8-0d29-5ab6-9a0d-be1a98996e9f
-- title:
--   Lemma 8 — operators on sub-distance components act as scalars on the code
-- statement:
--   Let $d$ be at most the distance of a stabilizer code with code projector $P_C$, syndrome projectors $\Pi_s$ and check graph $\Gamma$. Let $R$ be a set of qubits such that every connected component of $\Gamma[R]$ has fewer than $d$ vertices.
--
--   **Lemma 8.** For all operators $O_1,O_2$ supported on $R$ and every syndrome $s\in\Sigma$ there is a scalar $\lambda_s(O_1,O_2)$ with
--   $$P_C\,O_2^\dagger\,\Pi_s\,O_1\,P_C=\lambda_s(O_1,O_2)\,P_C.$$
--
--   No bound on $|R|$ itself is needed: only the sizes of the components matter.
--
--   Differences from the source:
--   - generalization: d is the code distance → any d such that every Pauli of weight < d with trivial syndrome acts on the code space as a scalar; reason: the true distance satisfies this
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 8, eq. (B23), p. 10

import Mathlib
import Definitions.hex_fb.hex_fe.Def_CoherentQLDPC_Code

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 8**, arXiv:2609.20537v1, p. 10. Let `R` be a set of physical qubits such that every
connected component of `Γ[R]` has fewer than `d` vertices, `d` at most the code distance. For any
operators `O₁, O₂` supported on `R` and any syndrome `s ∈ Σ` there is a scalar `λ` with
`P_C O₂† Π_s O₁ P_C = λ P_C` (B23). -/
theorem lemma_8 {n : ℕ} (C : StabilizerCode n) (hC : C.IsValid) (d : ℕ)
    (hd : C.DistanceAtLeast d) (R : Finset (Fin n)) (hR : AllComponentsSmall C.checkGraph R d)
    (O₁ O₂ : QOp n) (h₁ : SupportedOn O₁ R) (h₂ : SupportedOn O₂ R) (s : C.Syn) :
    ∃ μ : ℂ, C.codeProj * O₂ᴴ * C.proj s * O₁ * C.codeProj = μ • C.codeProj := by sorry

end CoherentQLDPC
