-- Prove2me | Theorems.hex_0f.hex_f0.Thm_AutLimits_lemma_1
-- name    : AutLimits.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:03.689966+00:00
-- url     : https://prove2.me/theorems/0ff0dced-c2f7-5610-a106-c82567fc3239
-- title:
--   Lemma 1 (p. 37) — Preserving-type in-sector-identity Clifford subgroups
-- statement:
--   **Lemma 1** (arXiv:2609.19250v1, p. 37). If G ≤ Sp(2k,F2) and every element of G has the form [[I, C],[B, I]] with C = Cᵀ, B = Bᵀ and CB = BC = 0, then G ⪯_{Sp(2k,F2)} U(2k,F2).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source: none.
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Lemma 1, p. 37

import Mathlib
import Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Lemma 1** (preserving-type in-sector-identity Clifford subgroups; arXiv:2609.19250v1, p. 37).
Let `G ≤ PCl_k ≅ Sp(2k, F₂)` be a subgroup every element of which has the form `[[I, C], [B, I]]`
with `C = Cᵀ`, `B = Bᵀ`, `CB = BC = 0` (Eq. (B9)). Then `G ⪯_{Sp(2k,F₂)} U(2k, F₂)`. -/
theorem lemma_1 {k : ℕ} (G : Subgroup (Sp (Fin k)))
    (hG : ∀ g ∈ G, ∃ Cm Bm : Matrix (Fin k) (Fin k) (ZMod 2), Cmᵀ = Cm ∧ Bmᵀ = Bm ∧
      Cm * Bm = 0 ∧ Bm * Cm = 0 ∧ toBMat g = Matrix.fromBlocks 1 Cm Bm 1) :
    ConjLE ⊤ G (U (Fin k)) := by sorry

end AutLimits
