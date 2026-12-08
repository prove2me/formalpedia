-- Prove2me | Theorems.hex_26.hex_46.Thm_AdvFaultPCP_theorem_5_1
-- name    : AdvFaultPCP.theorem_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:50:59.873881+00:00
-- url     : https://prove2.me/theorems/2646cbe5-1a42-569f-bd9e-ca1878dcfcd6
-- title:
--   Theorem 5.1: constant-alphabet mending fault-detecting and fault-tolerant compilation, polynomial-time constructible (corrected: per-timestep E_run, max(T̄,1), polynomial in the input length)
-- statement:
--   Main result on fault-detection and fault-tolerance (Theorem 1.1, p. 5, restates it informally). Logarithms are base 2.
--
--   1. (Mending fault-detecting gadget) Let $\eta>1$ satisfy Lemma 2.5. For every prime power $r$ and $0<\epsilon<1/8$ there is $\bar N_0(r,\epsilon)$ such that for every set $\bar N$ with $|\bar N|\ge\bar N_0$ there are an integer $M\in[|\bar N|^{1+\epsilon},|\bar N|^{1+4\epsilon}]$ and $[n,|K|,d]_r$ codes $C(r,\epsilon,K,\bar N)$, $K\subseteq\bar N$, with encoding maps (message dits labelled by $K$), $n\le\frac{\log\log|\bar N|}{\epsilon}M$, $d\ge M/2^{32}$, such that for every circuit $\bar{\mathcal R}$ on $r$-ary dits $\bar N$ using time $\bar T$ and gate set $\mathcal G=\{\mathrm{Init},\mathrm{Term},X^*,CX^*,CCX^*\}$, with input dits $K_{in}$ and output dits $K_{out}$, and every $\lambda_{run}\in[0,M/(\log|\bar N|)^{16\eta/\epsilon}]$, there are $T$, $N$ and $E_{det,t}\subseteq N$ with a mending fault-detecting gadget $(\mathcal R,(2^N|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out},\bigsqcup_t2^{E_{det,t}}|_{\ge\lambda_{det}})$ for $\bar{\mathcal R}(\cdot)$, $\mathcal R$ using space $|N|\le(\log|\bar N|)^2M$, time $T\le(\log|\bar N|)^{8/\epsilon}\max(\bar T,1)$ and gate set $\mathcal G$, where $D_\alpha=(C(r,\epsilon,K_\alpha,\bar N),\mathrm{Enc},2^{[n]}|_{\ge\lambda_\alpha})$, $\lambda_{in}=M/2^{32}$, $\lambda_{out}=(\log|\bar N|)^{16\eta/\epsilon}\lambda_{run}$, $\lambda_{det}=\lambda_{run}$.
--   2. (Fault-tolerant gadget) For every prime power $r$ there is $\bar N_0(r)$ such that for every $\bar N$ with $|\bar N|\ge\bar N_0$ there are $M\in[|\bar N|,2^{12(\log|\bar N|)^{2/3}}|\bar N|]$ and $[n,|K|,d]_r$ codes $C(r,K,\bar N)$ with $n\le(\log|\bar N|)M$, $d\ge M/2^{2(\log|\bar N|)^{1/3}}$, such that for every such $\bar{\mathcal R}$ and every $\lambda_{run}\in[0,M/2^{32(\log|\bar N|)^{2/3}}]$ there is a fault-tolerant gadget $(\mathcal R,(2^N|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out})$ for $\bar{\mathcal R}(\cdot)$, $\mathcal R$ using space $|N|\le2^{2(\log|\bar N|)^{2/3}}M$, time $T\le2^{4(\log|\bar N|)^{2/3}}\max(\bar T,1)$ and gate set $\mathcal G$, where $\lambda_{in}=M/2^{8(\log|\bar N|)^{1/3}}$ and $\lambda_{out}=2^{8(\log|\bar N|)^{2/3}}\lambda_{run}$.
--
--   Furthermore, in both statements, for fixed $r$ (and $\epsilon$) $\mathcal R$ is constructed from $\bar{\mathcal R}$ in polynomial time: each item is stated for one construction $\bar{\mathcal R}\mapsto\mathcal R$ (with the detector sets and the codeword-dit labels), computable in time polynomial in the length of the description of $(\bar N,\bar{\mathcal R})$, that serves every $\lambda_{run}$.
--
--   Differences from the source:
--   - correction: E_run = 2^N|≥λ_run (Items 1, 2) → (2^N|≥λ_run)^{⊔T} (per timestep); reason: notation: a fault lives on N^{⊔T}; Theorem 4.1 writes 2^{N′}|^{⊔T}_{≥λ_run} ((22), (25)) and the proofs of Claims 5.7 and 5.9 use "a fault with weight < λ_run in each timestep" (pp. 61, 66)
--   - correction: time T ≤ (log|N̄|)^{8/ε} · T̄ (Item 1) and T ≤ 2^{4(log|N̄|)^{2/3}} · T̄ (Item 2) → with max(T̄, 1) in place of T̄; reason: boundary: at T̄ = 0 the printed bound forces T = 0, R the identity, and then an input error of weight in [λ_out, λ_in) is neither corrected nor detected (λ_out < λ_in for small λ_run), so the printed statement fails; the proof's R always has the Init/Term layers of Theorem 4.1 and the x^r − x check (Item 1); excluded: none, only T̄ = 0 changes
--   - correction: "R can be constructed in poly(|N̄|) time from R̄" → Turing.TM2ComputableInPolyTime from the encoding of (N̄, R̄) (time polynomial in its length ≥ |N̄| + T̄); reason: boundary: for T̄ superpolynomial in |N̄| no algorithm can even read R̄ in poly(|N̄|) time
--   - correction: Item 2: λ̄_run = λ̄_run(r, ε, N̄) → λ̄_run = M/2^{32(log|N̄|)^{2/3}} (no ε); reason: typo: Item 2 has no ε
--   - reading: rho(u,n,d) = 1/(un (n/d)^u)^eta for the absolute constant eta > 1 of Lemma 2.5 [Vid15] → binders (eta : R) (1 < eta) (TensorTestable eta), rho eta u n d; reason: Lemma 2.5 is quoted, not proved here; the statement holds for every eta > 1 for which the quoted bound holds, which contains the paper's eta
--   - reading: the construction R̄ ↦ R and the quantifier "for every λ_run there exist T, N, E_det,t" → one polynomial-time algorithm (fixed before N̄) whose output serves every λ_run ∈ [0, λ̄_run]; reason: the construction of Sections 5.2-5.3 does not depend on λ_run; the Furthermore clause asserts the construction
--   - reading: M = M(ε, N̄), n(r, ε, N̄), d(r, ε, N̄), C(r, ε, K, N̄) → functions of N̄ (M, n), codes indexed by (N̄, K), chosen before the circuit R̄; reason: the paper's notation; one length n for D_in and D_out
--   - encoding: a set N̄ of r-ary dit labels; circuits R̄, R → N̄ a finite set of natural numbers; R̄, R given by well-formed gate-level descriptions (GCirc) over StdLabel F_r with all dits of R̄ in N̄; reason: every finite label set is in bijection with one and the statement is invariant under relabelling; an algorithm takes descriptions; every circuit using G has one
--   - encoding: space |N| → the number of dits active at some timestep; reason: the dits R uses
--   - encoding: [n, k, >= d]_q code (distance >= d) → linear code with a linear isomorphism Enc : F_q^K ~ C and DistAtLeast C d: every nonzero codeword has weight >= d; reason: same codes; the zero code is covered
--   - encoding: log → Real.logb 2; reason: logarithms are base 2 (Section 5.2, p. 55)
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Theorem 5.1, p. 52

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_58.hex_af.Def_AdvFaultPCP_Syntax

set_option autoImplicit false

namespace AdvFaultPCP

/-- Theorem 5.1 (main result on fault-detection and fault-tolerance; arXiv:2608.16860v1,
pp. 52-53). Logarithms are base 2; the dit set `N̄` is a finite set of natural numbers; circuits
are given by their gate-level descriptions (`GCirc`), and `alg` is the construction `R̄ ↦ R`,
computable in time polynomial in the length of the encoding of `(N̄, R̄)`.
1. (mending fault-detecting gadget) For every `η > 1` satisfying Lemma 2.5, every prime power `r`
   and every `0 < ε < 1/8` there is `N̄₀` such that for every `N̄` with `|N̄| ≥ N̄₀` there are an
   integer `M ∈ [|N̄|^{1+ε}, |N̄|^{1+4ε}]` and `[n, |K|, d]_r` codes `C(r, ε, K, N̄)`, `K ⊆ N̄`, with
   encoding maps (message dits labelled by `K`), `n ≤ (log log |N̄| / ε) M`, `d ≥ M/2^{32}`, such
   that for every circuit `R̄` on `r`-ary dits `N̄` using time `T̄` and gate set
   `G = {Init, Term, X^*, CX^*, CCX^*}` with input dits `K_in` and output dits `K_out`, and every
   `λ_run ∈ [0, M/(log |N̄|)^{16η/ε}]`, there are `T`, `N` and `E_{det,t} ⊆ N` with a mending
   fault-detecting gadget `(R, (2^N|_{≥λ_run})^{⊔T}, D_in, D_out, ⊔_t 2^{E_{det,t}}|_{≥λ_det})` for
   `R̄(·)`, `R` using space `|N| ≤ (log |N̄|)² M`, time `T ≤ (log |N̄|)^{8/ε} T̄` and gate set `G`,
   where `D_α = (C(r, ε, K_α, N̄), Enc, 2^{[n]}|_{≥λ_α})`, `λ_in = M/2^{32}`,
   `λ_out = (log |N̄|)^{16η/ε} λ_run`, `λ_det = λ_run`.
2. (fault-tolerant gadget) For every prime power `r` there is `N̄₀` such that for every `N̄` with
   `|N̄| ≥ N̄₀` there are `M ∈ [|N̄|, 2^{12 (log |N̄|)^{2/3}} |N̄|]` and `[n, |K|, d]_r` codes
   `C(r, K, N̄)` with `n ≤ (log |N̄|) M`, `d ≥ M / 2^{2 (log |N̄|)^{1/3}}`, such that for every such
   `R̄` and every `λ_run ∈ [0, M/2^{32 (log |N̄|)^{2/3}}]` there is a fault-tolerant gadget
   `(R, (2^N|_{≥λ_run})^{⊔T}, D_in, D_out)` for `R̄(·)`, `R` using space
   `|N| ≤ 2^{2 (log |N̄|)^{2/3}} M`, time `T ≤ 2^{4 (log |N̄|)^{2/3}} T̄` and gate set `G`, with
   `λ_in = M/2^{8 (log |N̄|)^{1/3}}`, `λ_out = 2^{8 (log |N̄|)^{2/3}} λ_run`.
Furthermore, in both statements, for fixed `r` (and `ε`) `R` is constructed from `R̄` in polynomial
time: each item states it for the construction `alg`. The bad-set family `ℰ_run` is per timestep
and the time bounds use `max(T̄, 1)` (see the differences list). -/
theorem theorem_5_1 :
    -- Item 1 (mending fault-detecting gadget), with the polynomial-time construction
    (∀ η : ℝ, 1 < η → TensorTestable η → ∀ (Fr : Type) [Field Fr] [Fintype Fr],
      ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ (N0 : ℕ) (M n : Finset ℕ → ℕ)
        (Code : ∀ Nb : Finset ℕ, Finset ℕ → Submodule Fr (Fin (n Nb) → Fr))
        (Enc : ∀ (Nb : Finset ℕ) (K : Finset ℕ), (↥K → Fr) ≃ₗ[Fr] Code Nb K)
        (alg : List ℕ × GCirc (StdLabel Fr) → GadgetOut (StdLabel Fr)),
        Nonempty (Turing.TM2ComputableInPolyTime (encSetCirc StdLabel.code)
          (encGadgetOut StdLabel.code) alg) ∧
        ∀ Nb : Finset ℕ, N0 ≤ Nb.card →
          (Nb.card : ℝ) ^ (1 + ε) ≤ M Nb ∧ (M Nb : ℝ) ≤ (Nb.card : ℝ) ^ (1 + 4 * ε) ∧
          (n Nb : ℝ) ≤ Real.logb 2 (Real.logb 2 Nb.card) / ε * M Nb ∧
          (∀ K ⊆ Nb, DistAtLeast (Code Nb K) ((M Nb : ℝ) / 2 ^ 32)) ∧
          ∀ Rb : GCirc (StdLabel Fr), Rb.WF StdLabel.gate →
            (Rb.toCircuit (StdLabel.gate (F := Fr))).spaceSet ⊆ Nb →
            (alg (Nb.sort (· ≤ ·), Rb)).circ.WF StdLabel.gate ∧
            (((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).spaceSet.card
              : ℝ) ≤ Real.logb 2 Nb.card ^ 2 * M Nb ∧
            (((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).T : ℝ) ≤
              Real.logb 2 Nb.card ^ (8 / ε) * max (Rb.T : ℝ) 1 ∧
            ∀ lamRun : ℝ, 0 ≤ lamRun → lamRun ≤ M Nb / Real.logb 2 Nb.card ^ (16 * η / ε) →
              IsFDGadget ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr)))
                  ((alg (Nb.sort (· ≤ ·), Rb)).inLabel (n := n Nb)) ((alg (Nb.sort (· ≤ ·), Rb)).outLabel (n := n Nb))
                  (perStep (atLeast lamRun)
                    ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).T)
                  (DCode.ofLinear (Enc Nb ((Rb.toCircuit (StdLabel.gate (F := Fr))).act 0))
                    ((M Nb : ℝ) / 2 ^ 32))
                  (DCode.ofLinear (Enc Nb ((Rb.toCircuit (StdLabel.gate (F := Fr))).act Rb.T))
                    (Real.logb 2 Nb.card ^ (16 * η / ε) * lamRun))
                  (detFamily
                    ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).T
                    (alg (Nb.sort (· ≤ ·), Rb)).detSet lamRun)
                  {(Rb.toCircuit (StdLabel.gate (F := Fr))).evalFin
                    ((Rb.toCircuit (StdLabel.gate (F := Fr))).act 0)
                    ((Rb.toCircuit (StdLabel.gate (F := Fr))).act Rb.T)} ∧
                IsMending ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr)))
                  ((alg (Nb.sort (· ≤ ·), Rb)).inLabel (n := n Nb)) ((alg (Nb.sort (· ≤ ·), Rb)).outLabel (n := n Nb))
                  (perStep (atLeast lamRun)
                    ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).T)
                  (DCode.ofLinear (Enc Nb ((Rb.toCircuit (StdLabel.gate (F := Fr))).act Rb.T))
                    (Real.logb 2 Nb.card ^ (16 * η / ε) * lamRun))
                  (detFamily
                    ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).T
                    (alg (Nb.sort (· ≤ ·), Rb)).detSet lamRun)
                  {(Rb.toCircuit (StdLabel.gate (F := Fr))).evalFin
                    ((Rb.toCircuit (StdLabel.gate (F := Fr))).act 0)
                    ((Rb.toCircuit (StdLabel.gate (F := Fr))).act Rb.T)}) ∧
    -- Item 2 (fault-tolerant gadget), with the polynomial-time construction
    (∀ (Fr : Type) [Field Fr] [Fintype Fr],
      ∃ (N0 : ℕ) (M n : Finset ℕ → ℕ)
        (Code : ∀ Nb : Finset ℕ, Finset ℕ → Submodule Fr (Fin (n Nb) → Fr))
        (Enc : ∀ (Nb : Finset ℕ) (K : Finset ℕ), (↥K → Fr) ≃ₗ[Fr] Code Nb K)
        (alg : List ℕ × GCirc (StdLabel Fr) → GadgetOut (StdLabel Fr)),
        Nonempty (Turing.TM2ComputableInPolyTime (encSetCirc StdLabel.code)
          (encGadgetOut StdLabel.code) alg) ∧
        ∀ Nb : Finset ℕ, N0 ≤ Nb.card →
          (Nb.card : ℝ) ≤ M Nb ∧
          (M Nb : ℝ) ≤ 2 ^ (12 * Real.logb 2 Nb.card ^ ((2 : ℝ) / 3)) * Nb.card ∧
          (n Nb : ℝ) ≤ Real.logb 2 Nb.card * M Nb ∧
          (∀ K ⊆ Nb, DistAtLeast (Code Nb K)
            ((M Nb : ℝ) / 2 ^ (2 * Real.logb 2 Nb.card ^ ((1 : ℝ) / 3)))) ∧
          ∀ Rb : GCirc (StdLabel Fr), Rb.WF StdLabel.gate →
            (Rb.toCircuit (StdLabel.gate (F := Fr))).spaceSet ⊆ Nb →
            (alg (Nb.sort (· ≤ ·), Rb)).circ.WF StdLabel.gate ∧
            (((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).spaceSet.card
              : ℝ) ≤ 2 ^ (2 * Real.logb 2 Nb.card ^ ((2 : ℝ) / 3)) * M Nb ∧
            (((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).T : ℝ) ≤
              2 ^ (4 * Real.logb 2 Nb.card ^ ((2 : ℝ) / 3)) * max (Rb.T : ℝ) 1 ∧
            ∀ lamRun : ℝ, 0 ≤ lamRun →
              lamRun ≤ M Nb / 2 ^ (32 * Real.logb 2 Nb.card ^ ((2 : ℝ) / 3)) →
              IsFTGadget ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr)))
                ((alg (Nb.sort (· ≤ ·), Rb)).inLabel (n := n Nb)) ((alg (Nb.sort (· ≤ ·), Rb)).outLabel (n := n Nb))
                (perStep (atLeast lamRun)
                  ((alg (Nb.sort (· ≤ ·), Rb)).circ.toCircuit (StdLabel.gate (F := Fr))).T)
                (DCode.ofLinear (Enc Nb ((Rb.toCircuit (StdLabel.gate (F := Fr))).act 0))
                  ((M Nb : ℝ) / 2 ^ (8 * Real.logb 2 Nb.card ^ ((1 : ℝ) / 3))))
                (DCode.ofLinear (Enc Nb ((Rb.toCircuit (StdLabel.gate (F := Fr))).act Rb.T))
                  (2 ^ (8 * Real.logb 2 Nb.card ^ ((2 : ℝ) / 3)) * lamRun))
                {(Rb.toCircuit (StdLabel.gate (F := Fr))).evalFin
                  ((Rb.toCircuit (StdLabel.gate (F := Fr))).act 0)
                  ((Rb.toCircuit (StdLabel.gate (F := Fr))).act Rb.T)}) := by sorry

end AdvFaultPCP
