-- Prove2me | Theorems.hex_1f.hex_e4.Thm_ConstTimeSurgeryHGP_lemma_7
-- name    : ConstTimeSurgeryHGP.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:09.81935+00:00
-- url     : https://prove2.me/theorems/1fe46872-0f23-5b34-88df-7cb456e5936b
-- title:
--   Lemma 7: $\dim B^\perp=M-t$ and $\bar Z^{\mathrm v}_{b_j}$ commutes with $\bar X^{\mathrm v}_i$
-- statement:
--   Let $b_1,\dots,b_t\in\mathbb F_2^M$ be linearly independent and define the orthogonal subspace
--
--   $$
--   B^{\perp}=\{x\in\mathbb F_2^M:\ x^{\top}b_i=0\ \text{for all } i\in[t]\}.
--   $$
--
--   Then $\dim B^{\perp}=M-t$ (so $B^\perp$ has a basis $\{b^\perp_i\}$ of $M-t$ vectors). Moreover, for every $j\in[t]$, every $b^\perp\in B^\perp$, all vectors $c\in\mathbb F_2^{n_C}$, $\bar d\in\mathbb F_2^{m_D}$ and unit vectors $e_g\in\mathbb F_2^{n_C}$, $e_l\in\mathbb F_2^{m_D}$, the operators on the qubit space $(C'_1\otimes D_0)\oplus(C'_0\otimes D_1)$
--
--   $$
--   \bar Z^{\mathrm v}_{b_j}=((b_j\otimes c)\otimes e_l,\,0),\qquad \bar X^{\mathrm v}=((b^\perp\otimes e_g)\otimes\bar d,\,0)
--   $$
--
--   commute: $(\bar X^{\mathrm v})^{\top}\bar Z^{\mathrm v}_{b_j}=0$ over $\mathbb F_2$.
--
--   The $X$ logicals built from $B^\perp$ are therefore unaffected by measuring the $Z$ logicals indexed by $B$, which is what makes them usable as witnesses for the distance of the remaining logicals.
--
--   **Formalization Note** $B^\perp$ is the kernel of the matrix whose rows are $b_1,\dots,b_t$. "Commutes" for a $Z$-type and an $X$-type Pauli operator means even overlap, the dot product over $\mathbb F_2$ of the two support vectors; second components are zero.
--
--   Differences from the source:
--   - generalization: $c$ and $\bar d$ the all-ones words of the toric codes, $n_C=m_C=n_D=m_D=d$ → arbitrary vectors $c$, $\bar d$ and arbitrary sizes; reason: the computation (B13) uses only $(b^\perp)^\top b_j=0$; the toric case is an instance.
--   - encoding: "commutes" → $\bar X^\top\bar Z=0$; reason: a $Z$-type and an $X$-type Pauli commute iff their supports overlap evenly.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Lemma 7 (eq. (B12)), p. 26; proof eq. (B13)

import Mathlib

namespace ConstTimeSurgeryHGP

/-- Lemma 7 (arXiv:2603.02157v1, p. 26): for linearly independent `b_1, …, b_t ∈ 𝔽₂^M`, the
orthogonal subspace `B^⊥ = {x : xᵀ b_i = 0 ∀ i}` (eq. (B12)) has dimension `M − t`; and for every
`b_j`, every `b^⊥ ∈ B^⊥`, all vectors `c ∈ 𝔽₂^{n_C}`, `d̄ ∈ 𝔽₂^{m_D}` and unit vectors
`e_g ∈ 𝔽₂^{n_C}`, `e_l ∈ 𝔽₂^{m_D}`, the qubit vectors `Z̄ = ((b_j ⊗ c) ⊗ e_l, 0)` and
`X̄ = ((b^⊥ ⊗ e_g) ⊗ d̄, 0)` on `(C′_1 ⊗ D_0) ⊕ (C′_0 ⊗ D_1)` have even overlap, `X̄ᵀ Z̄ = 0`. -/
theorem lemma_7 {M t : ℕ} (b : Fin t → Fin M → ZMod 2) (hb : LinearIndependent (ZMod 2) b) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.of b).mulVecLin) = M - t ∧
      ∀ (nC mC mD nD : ℕ) (j : Fin t) (x : Fin M → ZMod 2),
        x ∈ LinearMap.ker (Matrix.of b).mulVecLin →
        ∀ (c : Fin nC → ZMod 2) (dbar : Fin mD → ZMod 2) (g : Fin nC) (l : Fin mD),
          (Sum.elim (fun q : (Fin M × Fin nC) × Fin mD =>
              x q.1.1 * (Pi.single g 1 : Fin nC → ZMod 2) q.1.2 * dbar q.2)
              (0 : (Fin M × Fin mC) × Fin nD → ZMod 2)) ⬝ᵥ
            (Sum.elim (fun q : (Fin M × Fin nC) × Fin mD =>
              b j q.1.1 * c q.1.2 * (Pi.single l 1 : Fin mD → ZMod 2) q.2)
              (0 : (Fin M × Fin mC) × Fin nD → ZMod 2)) = 0 := by sorry

end ConstTimeSurgeryHGP
