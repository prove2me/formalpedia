-- Prove2me | Theorems.hex_0c.hex_09.Thm_SimpleOmega94_trace_network
-- name    : SimpleOmega94.trace_network
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T13:20:31.006705+00:00
-- url     : https://prove2.me/theorems/0c096be8-62a6-5eda-bf77-727aa9625340
-- title:
--   Universal network compilation and XOR-shifted RAM trace network (Lemma 8.1)
-- statement:
--   Establish the two trace-network compilation results for Section 8 (Lemma 8.1) over prime fields $\mathbb{F}_p$:
--
--   1. **Universal circuit-to-network compilation and deterministic RAM unrolling (Lemma 8.1(1)):**
--      - **(1a)** There exists a universal constant $C_1$ such that whenever a fan-in-$2$ Boolean circuit of $g$ gates maps $x \in \{0, 1\}^\ell$ to the bit-encoded wiring and $8$-entry $\mathbb{F}_p$-tables of a closed trivalent $\mathbb{F}_p$-network $\mathcal{N}(x)$ with at most $V$ vertices and $E$ internal edges, the function $U(x) := \operatorname{val}(\mathcal{N}(x))$ satisfies
--        \[
--          \operatorname{vol}_{\mathbb{F}_p}(U) \;\le\; C_1 \bigl(g + V E + V(\lfloor\log_2 p\rfloor + 1) + E + \ell + 1\bigr).
--        \]
--      - **(1b)** There exists a universal constant $C_2$ such that any deterministic $w$-bit word-RAM program `prog` running for $B$ steps on an $\ell$-bit input tape $x$ is simulated by a fan-in-$2$ Boolean circuit of at most $C_2 (\mathrm{len}(\mathrm{prog}) + 1)(B + 1)(B + \ell + \mathrm{outWords} + 1)(w + 1)^2$ gates outputting the final registers, halt/accept flags, and first `outWords` memory words.
--   2. **XOR-shifted trace network for nondeterministic acceptance count mod $p$ (Lemma 8.1(2)):**
--      There exists a universal constant $C_3$ such that for every prime $p$, word width $w \ge 1$, program `prog`, step bound $T \ge 1$, and input length $1 \le R \le 2^w$, putting $\nu := \lceil \log_2(R + 2T + 1) \rceil$ ($R + 2T < 2^\nu \le 2(R + 2T)$), there is a $D$-independent host graph on at most $C_3(\mathrm{len}(\mathrm{prog}) + 1)(w + \nu + 1)^4$ positions and edges of degree $\le 3$ with single-bit wires whose shifts lie solely in $\{0\} \cup \{\tau_k = 2^{k+1} - 1 : k < \nu\} \cup \{2^q : q < \nu\}$ and whose $\{0, 1\}$-valued $\mathbb{F}_p$-tables depend only on $D[i]$ in row $i < R$ (and are independent of $D$ for rows $\ge R$), such that for every input memory $D$ supported on $[0, R)$, the resulting `MaskedNet (ZMod p)` evaluates to
--      \[
--        \operatorname{val}(M) \;=\; \operatorname{ramAcceptCount}_p(\mathrm{prog}, T, D) \;\in\; \mathbb{F}_p.
--      \]

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace SimpleOmega94

/-- **Lemma 8.1 (Trace network):**
(1a) **Universal polynomial-size compilation of circuit-computed closed trivalent networks:**
any fan-in-2 Boolean circuit of `g` gates on `ℓ` input bits (with wire `ℓ` fixed to `false`
and gate `i` at wire `ℓ + 1 + i`) outputting the bit-encoding (active edges, port edge
indices, and `ZMod p`-table bit representations) of a closed trivalent `ZMod p`-network
`N(x)` with at most `V` vertices and `E` internal edges compiles into a trivalent
`ZMod p`-network computing `x ↦ (N x).eval Fin.elim0` of volume
`≤ C₁ * (g + V * E + V * (Nat.log2 p + 1) + E + ℓ + 1)`.
(1b) **Deterministic word-RAM unrolling into fan-in-2 Boolean circuits:**
any `w`-bit `RAMProgram` executed deterministically for `B` steps on input `x : Fin ℓ → Bool`
(loaded into `D_x[0 .. ℓ - 1]`) is simulated by a fan-in-2 Boolean circuit of size
`≤ C₂ * (prog.length + 1) * (B + 1) * (B + ℓ + outWords + 1) * (w + 1) ^ 2` outputting the
first `outWords` memory words, all 8 registers, and `halted`/`accepted`.
(2) **XOR-shifted trace network for `ramAcceptCount p prog T D`:**
for prime `p`, `w ≥ 1`, `prog : RAMProgram`, `T ≥ 1`, `R ≥ 1` with `R ≤ 2 ^ w`, and
`ν := Nat.clog 2 (R + 2 * T + 1)` (`R + 2 * T < 2 ^ ν ≤ 2 * (R + 2 * T)`), there exists a
`D`-independent host graph on `≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4` positions and
single-bit edges (`localDeg ≤ 3`, injective port incidence, shifts restricted to the
`2 * ν + 1` masks `0`, carry masks `2^{k+1} - 1`, and Batcher masks `2^q`) together with
`{0, 1}`-valued tables `tableOf D` whose row-`x` tables depend only on `D (bitsToNat x)`
when `bitsToNat x < R` and are independent of `D` when `bitsToNat x ≥ R`, such that the
resulting `MaskedNet (ZMod p)` evaluates to `ramAcceptCount p prog T D` for every `D`
supported on `0 .. R - 1`. -/
theorem trace_network :
    (∃ C₁ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)] (ℓ V E g : ℕ)
      (in1 in2 : Fin g → ℕ)
      (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
      (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
      (gateFn : Fin g → Bool → Bool → Bool)
      (edgeActOut : Fin E → Fin (ℓ + 1 + g))
      (portEdgeOut : Fin V → Fin 3 → Fin (Nat.clog 2 (E + 1)) → Fin (ℓ + 1 + g))
      (tableBitOut : Fin V → (Fin 3 → Bool) → Fin (Nat.log2 p + 1) → Fin (ℓ + 1 + g))
      (N : (Fin ℓ → Bool) → TensorNet (ZMod p) 0)
      (hN : ∀ x, (N x).isTrivalent ∧ (N x).numVerts ≤ V ∧ (N x).numIntEdges ≤ E),
      let circEval : (Fin ℓ → Bool) → Fin (ℓ + 1 + g) → Bool := fun x =>
        Fin.foldl g
          (fun wv i =>
            Function.update wv ⟨ℓ + 1 + i.1, by omega⟩
              (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                        (wv ⟨in2 i, by have := hin2 i; omega⟩)))
          (fun j => if h : j.1 < ℓ then x ⟨j.1, h⟩ else false)
      (∀ x (e : Fin E), circEval x (edgeActOut e) = decide (e.1 < (N x).numIntEdges)) →
      (∀ x (v : Fin V) (hv : v.1 < (N x).numVerts) (q : Fin 3)
          (hq : q.1 < (N x).deg ⟨v.1, hv⟩),
        bitsToNat (fun b => circEval x (portEdgeOut v q b)) =
          ((N x).wire ⟨v.1, hv⟩ ⟨q.1, hq⟩).elim Fin.val Fin.elim0) →
      (∀ x (v : Fin V) (a : Fin 3 → Bool),
        (bitsToNat (fun b => circEval x (tableBitOut v a b)) : ZMod p) =
          if hv : v.1 < (N x).numVerts then
            (N x).table ⟨v.1, hv⟩
              (fun q => a ⟨q.1, lt_of_lt_of_le q.2 ((hN x).1 ⟨v.1, hv⟩)⟩)
          else 1) →
      netVol (ZMod p) (fun x : Fin ℓ → Bool => (N x).eval Fin.elim0) ≤
        C₁ * (g + V * E + V * (Nat.log2 p + 1) + E + ℓ + 1)) ∧
    (∃ C₂ : ℕ, ∀ (w ℓ B outWords : ℕ) (prog : RAMProgram),
      ∃ (g : ℕ) (in1 in2 : Fin g → ℕ)
        (hin1 : ∀ i : Fin g, in1 i < ℓ + 1 + i.1)
        (hin2 : ∀ i : Fin g, in2 i < ℓ + 1 + i.1)
        (gateFn : Fin g → Bool → Bool → Bool)
        (memOut : Fin outWords → Fin w → Fin (ℓ + 1 + g))
        (regOut : Fin 8 → Fin w → Fin (ℓ + 1 + g))
        (haltedOut acceptedOut : Fin (ℓ + 1 + g)),
        g ≤ C₂ * (prog.length + 1) * (B + 1) * (B + ℓ + outWords + 1) * (w + 1) ^ 2 ∧
        let circEval : (Fin ℓ → Bool) → Fin (ℓ + 1 + g) → Bool := fun x =>
          Fin.foldl g
            (fun wv i =>
              Function.update wv ⟨ℓ + 1 + i.1, by omega⟩
                (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                          (wv ⟨in2 i, by have := hin2 i; omega⟩)))
            (fun j => if h : j.1 < ℓ then x ⟨j.1, h⟩ else false)
        ∀ (x : Fin ℓ → Bool),
          let D_x : ℕ → BitVec w := fun a =>
            if h : a < ℓ then (if x ⟨a, h⟩ then BitVec.ofNat w 1 else 0) else 0
          let st : RAMState w := (ramRun prog D_x B (fun _ => false)).1
          (∀ (a : Fin outWords) (b : Fin w),
            circEval x (memOut a b) = (st.mem a.1).getLsbD b.1) ∧
          (∀ (r : Fin 8) (b : Fin w),
            circEval x (regOut r b) = (st.regs r).getLsbD b.1) ∧
          circEval x haltedOut = st.halted ∧
          circEval x acceptedOut = st.accepted) ∧
    (∃ C₃ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (prog : RAMProgram) (T R : ℕ),
      1 ≤ w → 1 ≤ T → 1 ≤ R → R ≤ 2 ^ w →
      let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
      R + 2 * T < 2 ^ ν ∧ 2 ^ ν ≤ 2 * (R + 2 * T) ∧
      ∃ (numPos numEdges : ℕ)
        (src dst : Fin numEdges → Fin numPos)
        (shift : Fin numEdges → (Fin ν → Bool))
        (localDeg : Fin numPos → ℕ)
        (localPort : ∀ v : Fin numPos, Fin (localDeg v) → Σ _e : Fin numEdges, Fin 1 × Bool)
        (localPort_valid : ∀ v p',
          let info := localPort v p'
          (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
        (tableOf : (ℕ → BitVec w) → ∀ v : Fin numPos,
          (Fin ν → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
        numPos ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        numEdges ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        (∀ v : Fin numPos, localDeg v ≤ 3) ∧
        (Function.Injective (fun vp : Σ v : Fin numPos, Fin (localDeg v) =>
          localPort vp.1 vp.2)) ∧
        (∀ e : Fin numEdges,
          shift e = (fun _ => false) ∨
          (∃ k : Fin ν, shift e = fun j => decide (j.1 ≤ k.1)) ∨
          (∃ q : Fin ν, shift e = fun j => decide (j = q))) ∧
        (∀ D v x a, tableOf D v x a = 0 ∨ tableOf D v x a = 1) ∧
        (∀ D₁ D₂ v x, R ≤ bitsToNat x → tableOf D₁ v x = tableOf D₂ v x) ∧
        (∀ D₁ D₂ v x, bitsToNat x < R → D₁ (bitsToNat x) = D₂ (bitsToNat x) →
          tableOf D₁ v x = tableOf D₂ v x) ∧
        (∀ (D : ℕ → BitVec w), (∀ a, R ≤ a → D a = 0) →
          ({ mu := ν
             numPos := numPos
             numEdges := numEdges
             src := src
             dst := dst
             shift := shift
             width := fun _ => 1
             localDeg := localDeg
             localPort := localPort
             localPort_valid := localPort_valid
             table := tableOf D } : MaskedNet (ZMod p)).value =
            ramAcceptCount p prog T D)) := by
  sorry

end SimpleOmega94
