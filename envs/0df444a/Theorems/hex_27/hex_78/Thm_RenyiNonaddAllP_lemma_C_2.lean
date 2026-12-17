-- Prove2me | Theorems.hex_27.hex_78.Thm_RenyiNonaddAllP_lemma_C_2
-- name    : RenyiNonaddAllP.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:13.632201+00:00
-- url     : https://prove2.me/theorems/2778dcd7-6334-5d5b-a47d-5c3c02d6496e
-- title:
--   Lemma C.2 (scalar certificate): $\mathcal U_{k,t}(L,z)\le0\Rightarrow L^*_{k,t}\le L$
-- statement:
--   Let $k\ge2$ and $t\in(0,1)$. If $0<L<1$, $z\ge0$ and $\mathcal U_{k,t}(L,z)=z/k+q_t(1-L,z)+(k-1)q_t(-L,z)\le0$, where $q_t(a,z)=\frac{a-z+\sqrt{a^2-2az(1-2t)+z^2}}2$, then $L^*_{k,t}\le L$; that is, every $\lambda\in\Lambda_{k,t}$ satisfies $\lambda_i\le L$.
--
--   Differences from the source:
--   - encoding: Λ_{k,t} = {u/Σu : u ∈ D_{k,t}} → Lam k t requires Σ_i u_i > 0; reason: the quotient is undefined at Σu = 0; for t > 1/k² no u ∈ D_{k,t} has Σu = 0, so nothing is removed in the paper's range; asymptotic statements only see large k
--   - reading: "Throughout, k ≥ 2, and c_t, D_{k,t}, Λ_{k,t} are as in (18) and (21)" (no explicit range of t in Appendix C) → 0 < t < 1 (the range of (18)); reason: the range of t under which D_{k,t} is introduced in (18); the side condition Σu > 0 of Λ_{k,t} supplies the division in the proof
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma C.2, p. 22 (PDF 22)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma C.2** (A scalar certificate for the largest eigenvalue; arXiv:2607.15210v2, p. 22). If
`0 < L < 1`, `z ≥ 0` and `U_{k,t}(L, z) ≤ 0`, then `L*_{k,t} ≤ L`; that is, every `λ ∈ Λ_{k,t}`
satisfies `λ_i ≤ L`. -/
theorem lemma_C_2 (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (L z : ℝ)
    (hL0 : 0 < L) (hL1 : L < 1) (hz : 0 ≤ z) (hU : Ukt k t L z ≤ 0) :
    Lstar k t ≤ L ∧ ∀ l ∈ Lam k t, ∀ i : Fin k, l i ≤ L := by sorry

end RenyiNonaddAllP
