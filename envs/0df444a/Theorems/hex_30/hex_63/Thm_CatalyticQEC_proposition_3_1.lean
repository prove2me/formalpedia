-- Prove2me | Theorems.hex_30.hex_63.Thm_CatalyticQEC_proposition_3_1
-- name    : CatalyticQEC.proposition_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:21.742668+00:00
-- url     : https://prove2.me/theorems/30638769-5c7a-55fe-8532-680509dce187
-- title:
--   Proposition 3.1 — every [n, k, d]₄ code gives a non-degenerate [[n, 2k − n + c, d; c]] EAQEC code
-- statement:
--   Let $\mathcal C$ be an $\mathbb F_4$-linear $[n,k,d]_4$ code (dimension $k$, minimum distance $d$). Then for some integer $c\ge0$ the symplectic code $C=\gamma(\mathcal C)\le(\mathbb Z_2)^{2n}$ is a non-degenerate $[[n,2k-n+c,d;c]]$ EAQEC code: with $K=2k-n+c\ge0$, $\dim C=n+K-c$, $c=\tfrac12\dim\mathrm{symp}(C^\perp)$, every nonzero $u\in C$ has $\mathrm{wt}(u)\ge d$ and some nonzero $u\in C$ has $\mathrm{wt}(u)=d$. (Theorem 2.4 turns $C$ into the operational code.)
--
--   Differences from the source:
--   - reading: "an [[n, 2k − n + c, d; c]] EAQEC code exists" → the symplectic code C = span γ(code) with IsCodeParams n K c C, K = 2k − n + c, non-degenerate minimum weight exactly d; reason: the paper identifies codes with symplectic subspaces (Sec. 2.3-2.4; the proof ends with "C = rowspace(H)^⊥ defines a non-degenerate … code"); Theorem 2.4 supplies encoder and decoder
--   - reading: proof: "c = ½ dim symp(C)" → c = ½ dim symp(C^⊥) (IsCodeParams); reason: Theorem 2.4 and Sec. 7 use C^⊥ (Sec. 7: dim symp(C) = 2, dim symp(C^⊥) = 4, c = 2); the proof's C is a typo, not part of the statement
--   - encoding: [n, k, d]_4 code; 2k − n + c → Cq : Submodule F4 (Fin n → F4), finrank k, IsMinDist4 Cq d; K : ℕ with (K : ℤ) = 2k − n + c; reason: the zero code has no minimum distance; K ≥ 0 holds for every code
--   - encoding: F4 = {0, 1, ω, ω̄} with the tables of pp. 17-18, γ by its table → F4 = GaloisField 2 2, ω a root of x²+x+1, ω̄ = ω², γ(a) = (Tr(ωa) | Tr(ω̄a)), Tr a = a + a²; reason: the formula reproduces the table of γ on p. 17 (0→00, ω̄→01, 1→11, ω→10); either root of x²+x+1 gives an isomorphic presentation
-- source:
--   arXiv:quant-ph/0608027v2, Proposition 3.1, p. 18

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Proposition 3.1 (p. 18).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Proposition 3.1** (p. 18). If a classical `[n, k, d]₄` code exists, then for some integer `c ≥ 0` the
symplectic code `C = γ(code) ≤ (Z₂)^{2n}` is a non-degenerate `[[n, 2k - n + c, d; c]]` EAQEC code:
`dim C = 2k`, `c = ½ dim symp(C^⊥)`, every nonzero `u ∈ C` has `wt(u) ≥ d` and some has `wt(u) = d`. -/
theorem proposition_3_1 {n k d : ℕ} (Cq : Submodule F4 (Fin n → F4))
    (hk : Module.finrank F4 Cq = k) (hd : IsMinDist4 Cq d) :
    ∃ (c K : ℕ) (C : Submodule (ZMod 2) (SympVec (Fin n))),
      C = Submodule.span (ZMod 2) (gammaVec '' (Cq : Set (Fin n → F4))) ∧
      (K : ℤ) = 2 * k - n + c ∧ IsCodeParams n K c C ∧ IsNondegDist C d ∧
      ∃ u ∈ C, u ≠ 0 ∧ wt u = d := by sorry

end CatalyticQEC
