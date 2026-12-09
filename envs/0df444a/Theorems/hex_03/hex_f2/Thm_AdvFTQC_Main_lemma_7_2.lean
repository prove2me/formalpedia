-- Prove2me | Theorems.hex_03.hex_f2.Thm_AdvFTQC_Main_lemma_7_2
-- name    : AdvFTQC.Main.lemma_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:01:49.593686+00:00
-- url     : https://prove2.me/theorems/03f2cb75-1654-54e7-8089-e5b53176e640
-- title:
--   Lemma 7.2 — an $\mathbb F_q$ circuit is simulated by an $\mathbb F_{q'}$ circuit with $|\bar N'|\le8|\bar N|\log_2q$, time $\bar T\cdot O(\log q)$, up to postselection and proportionality
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $\mathbb F_q$ be a finite field, $\mathbb F_{q'}$ an extension field, $\iota:\mathbb F_q\to\mathbb F_{q'}$ the natural inclusion, and $\iota:\mathbb C^{\mathbb F_q\times\mathbb F_q}\to\mathbb C^{\mathbb F_{q'}\times\mathbb F_{q'}}$ the channel $\iota(|x\rangle\langle y|)=|\iota(x)\rangle\langle\iota(y)|$. Let $\bar{\mathcal Q}=(\bar{\mathcal Q}_1,\dots,\bar{\mathcal Q}_{\bar T};K_{\rm in},K_{\rm out})$ be a quantum circuit on $q$-dimensional qudits labelled by $\bar N$, using time $\bar T$ and gate set $\mathcal G=\{H^*,X^*,Z^*,CX^*,CCX^*,\mathrm{Init}_*,CF_*\}$ over $\mathbb F_q$.
--
--   Then there is a quantum circuit $\bar{\mathcal Q}'=(\bar{\mathcal Q}'_1,\dots,\bar{\mathcal Q}'_{\bar T'};K_{\rm in},K_{\rm out})$ on $q'$-dimensional qudits labelled by a set $\bar N'\supseteq\bar N$ with:
--   * $|\bar N'|\le|\bar N|\cdot8\log_2q$;
--   * time $\bar T'\le\bar T\cdot C\log_2q$;
--   * gate set $\mathcal G$ over $\mathbb F_{q'}$.
--
--   For every postselection $\zeta'$ for $\bar{\mathcal Q}'$ there is a postselection $\zeta$ for $\bar{\mathcal Q}$ such that $\bar{\mathcal Q}'[\zeta']\circ\iota^{\sqcup K_{\rm in}}\propto\iota^{\sqcup K_{\rm out}}\circ\bar{\mathcal Q}[\zeta]$ (47).
--
--   Differences from the source:
--   - encoding: quantum circuit (Q̄_1, …, Q̄_T̄; K_in, K_out) on qudits labelled by N̄, postselections ζ → Circuit on a finite type with inputs and outputs Finsets K_in, K_out embedded as subtypes, postselection vectors ζ ∈ C^M, Q̄[∗](·) = postRuns; reason: the circuit formalism of mission I (Definition 3.18); the same circuits
--   - encoding: N̄' ⊇ N̄ and Q̄' = (…; K_in, K_out) → an embedding j : N̄ ↪ N̄' with the inputs and outputs of Q̄' the images of K_in, K_out under j; reason: a superset of labels is an injection; same instances
--   - encoding: T̄' ≤ T̄ · O(log q) → ∃ C > 0, chosen before all data, with T̄' ≤ T̄ · C log₂ q; reason: the O(·) is uniform (Section 7 takes logarithms base 2; another base changes only C)
--   - encoding: Q̄'[ζ'] ∘ ι^{⊔K_in} ∝ ι^{⊔K_out} ∘ Q̄[ζ] → ∃ c ∈ ℂ, Q̄'[ζ'] ∘ ι^{⊔K_in} = c · (ι^{⊔K_out} ∘ Q̄[ζ]); reason: proportionality as in the proof (51), where the factor Σ_w ζ'_w may be 0
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 7.2, p. 82

import Mathlib
import Definitions.hex_31.hex_eb.Def_AdvFTQC_Main_FieldExt

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-- **Lemma 7.2** (increasing the logical alphabet; arXiv:2608.16857v2, p. 82). There is an absolute
constant `C > 0` (the `O(·)` of `T̄' ≤ T̄ · O(log q)`) such that the following holds. Let `F_q` be a
finite field, `F_{q'}` an extension field, and `ι : F_q → F_{q'}` the natural inclusion, with the
associated channel `ι(|x⟩⟨y|) = |ι(x)⟩⟨ι(y)|`. Let `Q̄ = (Q̄_1, …, Q̄_{T̄}; K_in, K_out)` be a quantum
circuit acting on `q`-dimensional qudits labelled by a set `N̄`, using time `T̄` and gate set
`G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}` over `F_q`. Then there is a quantum circuit
`Q̄' = (Q̄'_1, …, Q̄'_{T̄'}; K_in, K_out)` acting on `q'`-dimensional qudits labelled by a set
`N̄' ⊇ N̄` with `|N̄'| ≤ |N̄| · 8 log₂ q`, using time `T̄' ≤ T̄ · C log₂ q` and gate set `G` over `F_{q'}`,
such that for every postselection `ζ'` for `Q̄'` there is a postselection `ζ` for `Q̄` with
`Q̄'[ζ'] ∘ ι^{⊔K_in} ∝ ι^{⊔K_out} ∘ Q̄[ζ]` (47). -/
theorem lemma_7_2 : ∃ C : ℝ, 0 < C ∧
    ∀ {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
      [Algebra F F'] (Nb : Type) [Fintype Nb] [DecidableEq Nb] (Kin Kout : Finset Nb) (M : Type)
      (Tb : ℕ) (Qb : Circuit F Nb ↥Kin ↥Kout M Tb),
      Qb.inE = Function.Embedding.subtype _ → Qb.outE = Function.Embedding.subtype _ →
      Qb.IsWellFormed → Qb.UsesGateSet IsGateG →
      ∃ (Nb' : Type) (_ : Fintype Nb') (_ : DecidableEq Nb') (j : Nb ↪ Nb') (M' : Type) (Tb' : ℕ)
        (Qb' : Circuit F' Nb' ↥Kin ↥Kout M' Tb'),
        Qb'.inE = (Function.Embedding.subtype _).trans j ∧
        Qb'.outE = (Function.Embedding.subtype _).trans j ∧
        Qb'.IsWellFormed ∧ Qb'.UsesGateSet IsGateG ∧
        (Fintype.card Nb' : ℝ) ≤ Fintype.card Nb * (8 * Real.logb 2 (Fintype.card F)) ∧
        (Tb' : ℝ) ≤ Tb * (C * Real.logb 2 (Fintype.card F)) ∧
        ∀ ζ' : M' → ℂ, ∃ (ζ : M → ℂ) (c : ℂ),
          Qb'.postRun ζ' ∘ₗ iotaOp (F := F) (F' := F') ↥Kin =
            c • (iotaOp (F := F) (F' := F') ↥Kout ∘ₗ Qb.postRun ζ) := by sorry

end AdvFTQC.Main
