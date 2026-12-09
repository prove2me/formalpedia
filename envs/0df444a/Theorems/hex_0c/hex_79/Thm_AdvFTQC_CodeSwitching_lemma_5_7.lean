-- Prove2me | Theorems.hex_0c.hex_79.Thm_AdvFTQC_CodeSwitching_lemma_5_7
-- name    : AdvFTQC.CodeSwitching.lemma_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T06:41:29.104517+00:00
-- url     : https://prove2.me/theorems/0c79dde2-99cf-5020-98e8-111ad9ade5a2
-- title:
--   Lemma 5.7 — fault-tolerant downward and upward code switching between $C^{[u]}$ and $k_{\bar i}$ copies of $C^{[u]\setminus\{\bar i\}}$ (corrected: Item 2 needs $u\ge2$)
-- statement:
--   For $u\in\mathbb N$ and $i\in[u]$ let $C^i=(C^i_X,C^i_Z)$ be an $[[n_i,k_i]]_q$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}_i:\mathbb F_q^{k_i}\to C^i_Z/C^{i\perp}_X$. For $I\subseteq[u]$ let $N^I=\prod_{i\in I}[n_i]$, $K^I=\prod_{i\in I}[k_i]$, let $C^I=\bigotimes_{i\in I}C^i$ be the subsystem product code with product encoding map $\mathrm{Enc}^I$, and let $\Gamma^I=\{|0^{K^{I\prime}}\rangle\langle0^{K^{I\prime}}|\}$. Fix $\bar i\in[u]$. $K^{[u]}$ is identified with $k_{\bar i}$ copies of $K^{[u]\setminus\{\bar i\}}$, and $\bar{\mathcal O}=I_{K^{[u]}}$ is the identity channel under this identification.
--
--   1. **Downwards switching.** For $\lambda_{\rm in},\lambda_{\rm run}\ge0$ let $\lambda_{\rm out}=n_{\bar i}(\lambda_{\rm in}+(2n_{\bar i}^2+4)\lambda_{\rm run})$, $D_{\rm in}=(C^{[u]},\mathrm{Enc}^{[u]},\Gamma^{[u]},2^{N^{[u]}}|_{\ge\lambda_{\rm in}})$ and $D_{\rm out}=(C^{[u]\setminus\{\bar i\}},\mathrm{Enc}^{[u]\setminus\{\bar i\}},\Gamma^{[u]\setminus\{\bar i\}},2^{N^{[u]\setminus\{\bar i\}}}|_{\ge\lambda_{\rm out}})$. Then there is a quantum circuit $\mathcal Q$ using gate set $\{CX_*,\mathrm{Init}_*\}$, space $|N'|=2|N^{[u]}|$ and time $T\le2n_{\bar i}^2+4$ such that $(\mathcal Q,2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out}^{\sqcup k_{\bar i}})$ is a fault-tolerant gadget for $\bar{\mathcal O}$.
--   2. **Upwards switching.** Let $n,d$ be positive integers and $u\ge2$. Assume every $C^i$ has length $n_i=n$ and $C^i_X,C^i_Z$ have distance $\ge d$, and let $\mu(u-1,n,d)$ be the filling constant of Proposition 3.3. For $\lambda_{\rm in},\lambda_{\rm run}\ge0$ let $\lambda_{\rm out}=n\lambda_{\rm in}+50\mu(u-1,n,d)u^2n^5\lambda_{\rm run}$, $D_{\rm in}=(C^{[u]\setminus\{\bar i\}},\mathrm{Enc}^{[u]\setminus\{\bar i\}},\Gamma^{[u]\setminus\{\bar i\}},2^{N^{[u]\setminus\{\bar i\}}}|_{\ge\lambda_{\rm in}})$ and $D_{\rm out}=(C^{[u]},\mathrm{Enc}^{[u]},\Gamma^{[u]},2^{N^{[u]}}|_{\ge\lambda_{\rm out}})$. Then there is a quantum circuit $\mathcal Q$ using gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$, space $|N'|\le(u+2)|N^{[u]}|$ and time $T\le(u+2)n^2+7$ such that $(\mathcal Q,2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in}^{\sqcup k_{\bar i}},D_{\rm out})$ is a fault-tolerant gadget for $\bar{\mathcal O}$.
--
--   **Formalization Note** Only $I=[u]$ (`Cu`) and $I=[u]\setminus\{\bar i\}$ (`Cs`, indexed by the subtype `{i // i ≠ ī}`) enter the statement; each comes with its own product encoding map. The identification is `splitCopies k ī`: $x\mapsto(x_{\bar i},x|_{[u]\setminus\{\bar i\}})$, the copy index being the $\bar i$-th coordinate. In Item 1, $\bar{\mathcal O}$ is `relabelSup (splitCopies k ī)`; in Item 2 it is the inverse relabelling. $D^{\sqcup k_{\bar i}}$ is `unionCode` over `Fin (k ī)`. In Item 2, $\mu(u-1,n,d)=((u-1)n(n/d)^{u-1})^\eta$, where $\eta>0$ is any exponent for which the conclusion of Proposition 3.3 holds (`HasFillingBound η`).
--
--   Differences from the source:
--   - correction: Item 2 for every u ∈ ℕ (with ī ∈ [u], so u ≥ 1) → Item 2 assumes 2 ≤ u; reason: at u = 1, µ(0, n, d) = 0, so λ_out = n·λ_in, which is false. Counterexample in DISPROOF.md: u = n = d = 1, C^1 = (F_q, F_q), λ_in = 1, λ_run = 2; a single-qudit X fault on an output qudit in the last time step is E_run-avoiding and gives a logical X error, but λ_out = 1 forbids every nonempty error support. The proof invokes the initialization gadget of Lemma 5.4 on C^{[u]∖{ī}}, which needs u − 1 ≥ 1 factors. Only u = 1 is excluded
--   - reading: Item 2: D_in labelled "Γ_out = Γ^{[u]∖{ī}}, E_out = 2^{N^{[u]∖{ī}}}|_{≥λ_in}" and D_out labelled "Γ_in = Γ^{[u]}, E_in = 2^{N^{[u]}}|_{≥λ_out}" → D_in = (C^{[u]∖{ī}}, Enc^{[u]∖{ī}}, Γ^{[u]∖{ī}}, 2^{N^{[u]∖{ī}}}|_{≥λ_in}), D_out = (C^{[u]}, Enc^{[u]}, Γ^{[u]}, 2^{N^{[u]}}|_{≥λ_out}); reason: the labels are copied from Item 1 and swapped; the printed values (sets and thresholds) are what is formalized
--   - reading: Item 2: n, d ∈ ℕ and µ(u − 1, n, d) the filling constant of Proposition 3.3 → 1 ≤ n, 1 ≤ d; µ = fillingConst η (u − 1) n d for every η > 0 with HasFillingBound η; reason: µ(u − 1, n, d) = ((u−1)n(n/d)^{u−1})^η needs d ≥ 1 (with d = 0 Lean's n/0 = 0 would make µ = 0), and Proposition 3.3 is read for positive integers, as in mission III. Proposition 3.3 only asserts that some η exists, and quantifying over every admissible η specializes to it
--   - reading: "K^{[u]} is by definition equal to k_ī copies of K^{[u]∖{ī}}" and Ō = I_{K^{[u]}} → Ō = relabelSup (splitCopies k ī) (Item 1) and its inverse (Item 2), with copy index x_ī; reason: the natural identification of ∏_i [k_i] with [k_ī] × ∏_{i≠ī} [k_i]; it matches the circuit of the proof, which keeps the first k_ī qudits of each direction-ī column
--   - encoding: product codes C^I with product encoding maps Enc^I for all I ⊆ [u] → the two codes used, C^{[u]} (Cu) and C^{[u]∖{ī}} (Cs on the subtype {i // i ≠ ī}), with IsProductEncoding hypotheses; reason: no other C^I occurs in the statement
--   - encoding: D^{⊔k_ī} and the qudits [k_ī] × N^{[u]∖{ī}} → unionCode over Fin (k ī); sigma types Σ _ : Fin (k ī), (∀ i : {i // i ≠ ī}, Fin (n i)); reason: Definition 3.26 with sigma types
--   - reading: Q uses gate set {CX*, Init*} (Item 1) and {CX*, Init*, CF*} (Item 2): each Q_t is a tensor product of gates of the set on disjoint qudits → UsesGateSet: each step is a product of gates of {CX*, Init*} (Item 1) and {CX*, Init*, CF*} (Item 2) on pairwise disjoint qudits, qudits not acted on are idle, and CF postselection blocks (if any) partition the postselection coordinates M; reason: Definition 3.18 does not mention idle qudits, but the paper's own circuits leave qudits idle (as in mission III)
--   - encoding: a quantum circuit Q using space N and time T → existential finite qudit type N', time T : ℕ, postselection coordinates M and Q : Circuit F N' I O M T; space is Fintype.card N'; reason: Lean convention for "there exists a circuit"; the identification of N_in, N_out with the code qudits is the embedding of Definition 3.27
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.7, pp. 49-50

import Mathlib
import Definitions.hex_a1.hex_06.Def_AdvFTQC_CodeSwitching_LogicalOps
import Definitions.hex_29.hex_bd.Def_AdvFTQC_CodeSwitching_Filling
import Definitions.hex_54.hex_47.Def_AdvFTQC_CodeSwitching_FaultTolerance

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.7** (fault-tolerant code switching; arXiv:2608.16857v2, pp. 49-50). For `u ∈ ℕ` and
`i ∈ [u]` let `C^i = (C^i_X, C^i_Z)` be an `[[n_i, k_i]]_q` CSS non-subsystem code with CSS
encoding map `Enc_i : F_q^{k_i} → C^i_Z / C^{i⊥}_X`. For `I ⊆ [u]` let `N^I = ∏_{i ∈ I} [n_i]`,
`K^I = ∏_{i ∈ I} [k_i]`, `C^I = ⊗_{i ∈ I} C^i` the subsystem product code with product encoding
map `Enc^I`, and `Γ^I = {|0^{K^{I'}}⟩⟨0^{K^{I'}}|}`; this is used for `I = [u]` (`Cu`) and
`I = [u] ∖ {ī}` (`Cs`), for an arbitrary `ī ∈ [u]`. `K^{[u]}` is identified with `k_ī` copies of
`K^{[u]∖{ī}}` by `x ↦ (x_ī, x|_{[u]∖{ī}})`, and `Ō = I_{K^{[u]}}` is the identity channel under
this identification.

1. (Downwards switching) For `λ_in, λ_run ≥ 0` let `λ_out = n_ī(λ_in + (2n_ī² + 4)λ_run)`,
   `D_in = (C^{[u]}, Enc^{[u]}, Γ^{[u]}, 2^{N^{[u]}}|_{≥λ_in})` and
   `D_out = (C^{[u]∖{ī}}, Enc^{[u]∖{ī}}, Γ^{[u]∖{ī}}, 2^{N^{[u]∖{ī}}}|_{≥λ_out})`. Then there is a
   quantum circuit `Q` using gate set `{CX*, Init*}`, space `|N'| = 2|N^{[u]}|` and time
   `T ≤ 2n_ī² + 4` such that `(Q, 2^{N'}|^{⊔T}_{≥λ_run}, D_in, D_out^{⊔k_ī})` is a fault-tolerant
   gadget for `Ō = I_{K^{[u]}}`.
2. (Upwards switching) Let `η > 0` be an exponent for which Proposition 3.3 holds and
   `µ(u − 1, n, d)` the filling constant. Let `n, d` be positive integers, `u ≥ 2`, every `C^i` of
   length `n_i = n`, and `C^i_X, C^i_Z` of distance `≥ d`. For `λ_in, λ_run ≥ 0` let
   `λ_out = n λ_in + 50 µ(u − 1, n, d) u² n⁵ λ_run`,
   `D_in = (C^{[u]∖{ī}}, Enc^{[u]∖{ī}}, Γ^{[u]∖{ī}}, 2^{N^{[u]∖{ī}}}|_{≥λ_in})` and
   `D_out = (C^{[u]}, Enc^{[u]}, Γ^{[u]}, 2^{N^{[u]}}|_{≥λ_out})`. Then there is a quantum circuit
   `Q` using gate set `{CX*, Init*, CF*}`, space `|N'| ≤ (u + 2)|N^{[u]}|` and time
   `T ≤ (u + 2)n² + 7` such that `(Q, 2^{N'}|^{⊔T}_{≥λ_run}, D_in^{⊔k_ī}, D_out)` is a
   fault-tolerant gadget for `Ō = I_{K^{[u]}}`. -/
theorem lemma_5_7 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u : ℕ) (n k : Fin u → ℕ)
    (Ci : ∀ i, EncodedCode F (Fin (n i)) (Fin (k i)) Empty)
    {K'u : Type} [Fintype K'u] [DecidableEq K'u]
    (Cu : EncodedCode F (∀ i, Fin (n i)) (∀ i, Fin (k i)) K'u) (hCu : IsProductEncoding Ci Cu)
    (ib : Fin u)
    {K's : Type} [Fintype K's] [DecidableEq K's]
    (Cs : EncodedCode F (∀ i : {i // i ≠ ib}, Fin (n i)) (∀ i : {i // i ≠ ib}, Fin (k i)) K's)
    (hCs : IsProductEncoding (fun i : {i // i ≠ ib} => Ci i.1) Cs) :
    -- Item 1 (downwards switching)
    (∀ lamIn lamRun : ℝ, 0 ≤ lamIn → 0 ≤ lamRun →
      ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
        (Q : Circuit F N' (∀ i, Fin (n i)) (Σ _ : Fin (k ib), ∀ i : {i // i ≠ ib}, Fin (n i)) M T),
        Q.UsesGateSet IsCXInit ∧ Fintype.card N' = 2 * ∏ i, n i ∧ T ≤ 2 * n ib ^ 2 + 4 ∧
        IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
          (⟨Cu, {initState (fun _ => false)}, atLeast (allSubsets _) lamIn⟩ :
            DecoratedCode F _ _ _)
          (unionCode fun _ : Fin (k ib) =>
            (⟨Cs, {initState (fun _ => false)}, atLeast (allSubsets _)
              (n ib * (lamIn + (2 * n ib ^ 2 + 4) * lamRun))⟩ : DecoratedCode F _ _ _))
          {relabelSup (splitCopies k ib)}) ∧
    -- Item 2 (upwards switching)
    (∀ (η : ℝ), 0 < η → HasFillingBound η →
      ∀ (nn d : ℕ), 1 ≤ nn → 1 ≤ d → 2 ≤ u → (∀ i, n i = nn) →
      (∀ i, (d : ℕ∞) ≤ codeDistance (Ci i).CX) → (∀ i, (d : ℕ∞) ≤ codeDistance (Ci i).CZ) →
      ∀ lamIn lamRun : ℝ, 0 ≤ lamIn → 0 ≤ lamRun →
      ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
        (Q : Circuit F N' (Σ _ : Fin (k ib), ∀ i : {i // i ≠ ib}, Fin (n i)) (∀ i, Fin (n i)) M T),
        Q.UsesGateSet IsCXInitCF ∧ Fintype.card N' ≤ (u + 2) * ∏ i, n i ∧
        T ≤ (u + 2) * nn ^ 2 + 7 ∧
        IsFTGadget Q (badPow (atLeast (allSubsets N') lamRun) T)
          (unionCode fun _ : Fin (k ib) =>
            (⟨Cs, {initState (fun _ => false)}, atLeast (allSubsets _) lamIn⟩ :
              DecoratedCode F _ _ _))
          (⟨Cu, {initState (fun _ => false)}, atLeast (allSubsets _)
            (nn * lamIn + 50 * fillingConst η (u - 1) nn d * u ^ 2 * nn ^ 5 * lamRun)⟩ :
            DecoratedCode F _ _ _)
          {relabelSup (splitCopies k ib).symm}) := by sorry

end AdvFTQC.CodeSwitching
