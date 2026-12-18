-- Prove2me | Theorems.hex_28.hex_31.Thm_FTQLPhases_lemma_7
-- name    : FTQLPhases.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:05.645746+00:00
-- url     : https://prove2.me/theorems/2831d0df-2209-50fa-9e38-563f70d20b80
-- title:
--   Lemma 7 — the Pauli support distribution is dominated by that of any decomposition
-- statement:
--   Let $N=\{\sqrt{\mathrm{pr}(P)}P\}$ be a channel with a Pauli representation ($P$ Pauli operators on $d\ge2$-dimensional qudits). Then every decomposition $N(\cdot)=\sum_\alpha\mathrm{pr}_N(\alpha)\Phi_\alpha(\cdot)$ satisfies, for all $A\subseteq Q$,
--   $$\sum_{P:\operatorname{supp}P\supseteq A}\mathrm{pr}(P)\le\sum_{\alpha:\operatorname{supp}\Phi_\alpha\supseteq A}\mathrm{pr}_N(\alpha).\qquad(B15)$$
--
--   Differences from the source:
--   - encoding: Pauli representation {√pr(P) P}, P ∈ 𝒫 → a finite list of Pauli group elements ω^{c_i} P_{w_i} with weights pr_i (repetitions allowed); reason: a channel has finitely many Kraus operators; repeated Paulis contribute their total weight on both sides
--   - encoding: any decomposition N = Σ_α pr_N(α) Φ_α → any finite valid decomposition (KDecomp) representing N; reason: terms of equal support can be merged
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 7, p. 28 (Appendix B, Eq. (B15))

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 7, p. 28 (Appendix B, Eq. (B15)).
A Pauli representation `N = {√pr(P) P}` is a finite list of Pauli operators `P_i = ω^{c_i} P_{w_i}`
with weights; any decomposition is a valid `KDecomp` representing `N`.
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 7.** For a channel with Pauli representation `N = {√pr(P) P}`, every decomposition
`N = Σ_α pr_N(α) Φ_α` satisfies `Σ_{P : supp P ⊇ A} pr(P) ≤ Σ_{α : supp Φ_α ⊇ A} pr_N(α)` for all
`A ⊆ Q`. -/
theorem lemma_7 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ι : Type} [Fintype ι] (pr : ι → ℝ) (P : ι → ZMod d × PauliVec V d)
    (hpr : ∀ i, 0 ≤ pr i) (hsum : ∑ i, pr i = 1) (N : SupOp (Cfg V d) (Cfg V d))
    (hN : ∀ X, N X = ∑ i, (pr i : ℂ) •
      ((omega d ^ (P i).1.val • pauliOp (P i).2) * X * (omega d ^ (P i).1.val • pauliOp (P i).2)ᴴ))
    (Dc : KDecomp V d) (hD : Dc.Represents N) :
    ∀ A : Finset V, (∑ i, if A ⊆ pvSupp (P i).2 then pr i else 0) ≤
      ∑ α, if A ⊆ chanSupp (Dc.chan α) then Dc.pr α else 0 := by sorry

end FTQLPhases
