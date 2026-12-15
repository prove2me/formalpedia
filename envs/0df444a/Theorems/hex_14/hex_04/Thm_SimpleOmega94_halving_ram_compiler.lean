-- Prove2me | Theorems.hex_14.hex_04.Thm_SimpleOmega94_halving_ram_compiler
-- name    : SimpleOmega94.halving_ram_compiler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T05:01:05.303408+00:00
-- url     : https://prove2.me/theorems/1404e1eb-8722-5d04-8a19-d83e9691ce45
-- title:
--   Verified Compositional Word-RAM Compiler with Bounded Nondeterminism
-- statement:
--   We establish a verified compositional word-RAM compiler with bounded nondeterminism targeting the fixed `RAMProgram` instruction set of Definition `Def_SimpleOmega94_Networks`, used to construct the fixed program $\mathrm{progH3}$ in Proposition 7.4 Part (2) `(H3)`:
--
--   There exists a structured imperative language $\mathrm{Frag}$ equipped with:
--   - a top-level compiler $\mathrm{fInitRun} : \mathrm{Frag} \to \mathrm{RAMProgram}$,
--   - frame-addressed memory and scalar operations (`fSkip`, `fSeq`, `fSet`, `fCopy`, `fLoad`, `fStore`, `fStoreAbs0`, `fAdd`, `fSub`, `fXor`, `fShl`, `fShr`, `fTestBit`),
--   - word-size-independent logarithmic register routines (`fMul`, `fDivMod`, `fAnd`, `fLog2`, `fClog2`) running in $O(\log(a + 1) + 1)$ steps independently of the word width $w$,
--   - structured control flow (`fIfLt`, `fWhileLt`) supporting data-dependent branching inside loops,
--   - bounded nondeterministic range selection (`fGuessRange`) branching canonically over $\mathrm{Fin}\,b$ via coin flips and rejection, and
--   - a compositional behavioral specification $\mathrm{FragSpec}(f, w, \mathrm{FP}, \mathrm{memBound}, \mathrm{mem}_0, S, m, \mathrm{outMem})$
--
--   satisfying:
--   1. **Compositional soundness and step-budget rules:** Every primitive, loop, conditional, sequential composition, and nondeterministic range guess obeys its exact functional semantics and explicit step bound (e.g., $O(1)$ for straight-line operations and $O(\log(a + 1) + 1)$ for arithmetic/bitwise/logarithmic/guess routines), while preserving memory values $< 2^w$ below $\mathrm{memBound}$ and leaving all addresses $\ge \mathrm{memBound}$ untouched.
--   2. **Top-level execution and canonical accepting-path bijection:** For any fragment $f$ satisfying $\mathrm{FragSpec}(f, w, \mathrm{FP}, \mathrm{memBound}, \mathrm{memInit}, S, m, \mathrm{outMem})$ on input memory $D_{\mathrm{in}} : \mathbb{N} \to \{0,1\}^w$ with frame pointer $\mathrm{FP} = 7 + 4\, D_{\mathrm{in}}(2) + 16$ and budget $T \ge S + 80$, running $\mathrm{fInitRun}(f)$ for $T$ steps halts on every coin tape, leaves memory $\ge \mathrm{memBound}$ unchanged, and induces a canonical bijection
--      $$e_{\mathrm{Acc}} : \bigl\{\mathrm{coins} \in \{0,1\}^T \mid \mathrm{ramAccepts}(\mathrm{fInitRun}(f), T, D_{\mathrm{in}}, \mathrm{coins}) = \mathrm{true}\bigr\} \;\simeq\; \mathrm{Fin}\,m$$
--      such that every accepting execution terminates with memory $\mathrm{mem}[a] = \mathrm{outMem}(e_{\mathrm{Acc}}(\mathrm{coins}), a) \bmod 2^w$ for all $a < \mathrm{memBound}$.
--
--   This theorem cleanly separates low-level word-RAM instruction verification from the high-level halving-pass algorithm in Proposition 7.4 Part (2).

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Verified Compositional Word-RAM Compiler (for Proposition 7.4 Part (2) `(H3)`):**
Provides a structured imperative + bounded-nondeterminism fragment language `Frag` compiling
directly to `RAMProgram` (`List RAMInstr` from `Def_SimpleOmega94_Networks.lean`) with:
- Frame-pointer addressing (`r7 = FP = 7 + 4 * D_in 2 + 16`), so named variables `v : ℕ` live at
  `mem[FP + v]` without clobbering input `D_in[0 .. 7 + 4 * numEdges - 1]`, while `fLoad`/`fStore`
  access absolute addresses `< memBound` (both `D_in` and dynamically allocated heap arrays) and
  `fStoreAbs0` writes the final `outPtr` to `mem[0]`.
- `O(log(a + 1) + 1)` word-size-independent register algorithms for `fMul` (exact mod `2^w`),
  `fDivMod`, `fLog2`, `fClog2`, `fAnd`, `fTestBit`, and `fGuessRange` (`Fin b` bijection via
  canonical `guessBit` coins + `haltReject` on `≥ b`).
- A single unified compositional specification `FragSpec f w FP memBound mem₀ S m outMem` supporting
  arbitrary `fSeq`, `fIfLt`, `fWhileLt`, and data-dependent branching inside `fWhileLt`, plus a
  top-level `fInitRun` theorem producing exact halting, memory preservation `a ≥ memBound`, and the
  canonical accepting-path bijection `eAcc : { coins // ramAccepts ... } ≃ Fin m`. -/
theorem halving_ram_compiler :
    ∃ (Frag : Type)
      (fInitRun : Frag → RAMProgram)
      (fSkip : Frag)
      (fSeq : Frag → Frag → Frag)
      (fSet : ℕ → ℕ → Frag)
      (fCopy : ℕ → ℕ → Frag)
      (fLoad : ℕ → ℕ → Frag)
      (fStore : ℕ → ℕ → Frag)
      (fStoreAbs0 : ℕ → Frag)
      (fAdd : ℕ → ℕ → ℕ → Frag)
      (fSub : ℕ → ℕ → ℕ → Frag)
      (fXor : ℕ → ℕ → ℕ → Frag)
      (fShl : ℕ → ℕ → ℕ → Frag)
      (fShr : ℕ → ℕ → ℕ → Frag)
      (fMul : ℕ → ℕ → ℕ → Frag)
      (fDivMod : ℕ → ℕ → ℕ → ℕ → Frag)
      (fAnd : ℕ → ℕ → ℕ → Frag)
      (fTestBit : ℕ → ℕ → ℕ → Frag)
      (fLog2 : ℕ → ℕ → Frag)
      (fClog2 : ℕ → ℕ → Frag)
      (fIfLt : ℕ → ℕ → Frag → Frag → Frag)
      (fWhileLt : ℕ → ℕ → Frag → Frag)
      (fGuessRange : ℕ → ℕ → Frag)
      (FragSpec : Frag → ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → (m : ℕ) → (Fin m → (ℕ → ℕ)) → Prop),
      -- (1) Monotonicity in step budget and branch re-indexing
      (∀ f w FP memBound mem₀ S S' m m' outMem (e : Fin m' ≃ Fin m),
        S ≤ S' →
        FragSpec f w FP memBound mem₀ S m outMem →
        FragSpec f w FP memBound mem₀ S' m' (fun i => outMem (e i))) ∧
      -- (2) Output memory invariant (`< 2^w` and untouched `≥ memBound`)
      (∀ f w FP memBound mem₀ S m outMem,
        FragSpec f w FP memBound mem₀ S m outMem →
        ∀ i a, (a < memBound → outMem i a < 2 ^ w) ∧ (memBound ≤ a → outMem i a = mem₀ a)) ∧
      -- (3) `fSkip`
      (∀ w FP memBound mem₀,
        1 ≤ w → FP ≤ memBound → memBound < 2 ^ w → (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec fSkip w FP memBound mem₀ 0 1 (fun _ => mem₀)) ∧
      -- (4) `fSeq` (dependent branching composition via `finSigmaFinEquiv`)
      (∀ f₁ f₂ w FP memBound mem₀ S₁ S₂ (m₁ : ℕ) out₁ (m₂ : Fin m₁ → ℕ)
          (out₂ : ∀ i : Fin m₁, Fin (m₂ i) → (ℕ → ℕ)),
        FragSpec f₁ w FP memBound mem₀ S₁ m₁ out₁ →
        (∀ i : Fin m₁, FragSpec f₂ w FP memBound (out₁ i) S₂ (m₂ i) (out₂ i)) →
        FragSpec (fSeq f₁ f₂) w FP memBound mem₀ (S₁ + S₂) (∑ i : Fin m₁, m₂ i)
          (fun idx =>
            let p := (finSigmaFinEquiv (n := m₂)).symm idx
            out₂ p.1 p.2)) ∧
      -- (5) `fSet dst val`
      (∀ dst val w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → memBound < 2 ^ w → (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fSet dst val) w FP memBound mem₀ 10 1
          (fun _ => Function.update mem₀ (FP + dst) (val % 2 ^ w))) ∧
      -- (6) `fCopy dst src`
      (∀ dst src w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + src < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fCopy dst src) w FP memBound mem₀ 10 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + src)))) ∧
      -- (7) `fLoad dst addrVar`
      (∀ dst addrVar w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + addrVar < memBound →
        mem₀ (FP + addrVar) < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fLoad dst addrVar) w FP memBound mem₀ 12 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (mem₀ (FP + addrVar))))) ∧
      -- (8) `fStore addrVar srcVar`
      (∀ addrVar srcVar w FP memBound mem₀,
        1 ≤ w → FP + addrVar < memBound → FP + srcVar < memBound →
        mem₀ (FP + addrVar) < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fStore addrVar srcVar) w FP memBound mem₀ 12 1
          (fun _ => Function.update mem₀ (mem₀ (FP + addrVar)) (mem₀ (FP + srcVar)))) ∧
      -- (9) `fStoreAbs0 srcVar`
      (∀ srcVar w FP memBound mem₀,
        1 ≤ w → 0 < memBound → FP + srcVar < memBound → memBound < 2 ^ w →
        (∀ a, a < memBound → mem₀ a < 2 ^ w) →
        FragSpec (fStoreAbs0 srcVar) w FP memBound mem₀ 10 1
          (fun _ => Function.update mem₀ 0 (mem₀ (FP + srcVar)))) ∧
      -- (10) `fAdd dst a b` (exact mod `2^w`)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fAdd dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) + mem₀ (FP + b)) % 2 ^ w))) ∧
      -- (11) `fSub dst a b` (exact when `mem[FP+b] ≤ mem[FP+a]`)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        mem₀ (FP + b) ≤ mem₀ (FP + a) →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fSub dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) - mem₀ (FP + b)))) ∧
      -- (12) `fXor dst a b`
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fXor dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) ^^^ mem₀ (FP + b)))) ∧
      -- (13) `fShl dst a b` (exact mod `2^w`)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fShl dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) <<< mem₀ (FP + b)) % 2 ^ w))) ∧
      -- (14) `fShr dst a b`
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fShr dst a b) w FP memBound mem₀ 15 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) >>> mem₀ (FP + b)))) ∧
      -- (15) `fMul dst a b` (exact mod `2^w` in `O(log(a+1)+1)` steps, independent of `w`!)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fMul dst a b) w FP memBound mem₀ (30 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) ((mem₀ (FP + a) * mem₀ (FP + b)) % 2 ^ w))) ∧
      -- (16) `fDivMod dstQ dstR a b` (in `O(log(a+1)+1)` steps, independent of `w`!)
      (∀ dstQ dstR a b w FP memBound mem₀,
        1 ≤ w → dstQ ≠ dstR →
        FP + dstQ < memBound → FP + dstR < memBound →
        FP + a < memBound → FP + b < memBound →
        1 ≤ mem₀ (FP + b) → 2 * (mem₀ (FP + a) + 1) < 2 ^ w →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fDivMod dstQ dstR a b) w FP memBound mem₀
          (40 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update
            (Function.update mem₀ (FP + dstQ) (mem₀ (FP + a) / mem₀ (FP + b)))
            (FP + dstR) (mem₀ (FP + a) % mem₀ (FP + b)))) ∧
      -- (17) `fAnd dst a b` (bitwise AND in `O(log(a+1)+1)` steps, independent of `w`!)
      (∀ dst a b w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + b < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fAnd dst a b) w FP memBound mem₀ (35 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) (mem₀ (FP + a) &&& mem₀ (FP + b)))) ∧
      -- (18) `fTestBit dst a k`
      (∀ dst a k w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound → FP + k < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fTestBit dst a k) w FP memBound mem₀ 20 1
          (fun _ => Function.update mem₀ (FP + dst)
            (if Nat.testBit (mem₀ (FP + a)) (mem₀ (FP + k)) then 1 else 0))) ∧
      -- (19) `fLog2 dst a`
      (∀ dst a w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fLog2 dst a) w FP memBound mem₀ (25 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) (Nat.log 2 (mem₀ (FP + a))))) ∧
      -- (20) `fClog2 dst a`
      (∀ dst a w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + a < memBound →
        2 * (mem₀ (FP + a) + 1) < 2 ^ w →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fClog2 dst a) w FP memBound mem₀ (25 * (Nat.log 2 (mem₀ (FP + a) + 1) + 2)) 1
          (fun _ => Function.update mem₀ (FP + dst) (Nat.clog 2 (mem₀ (FP + a))))) ∧
      -- (21) `fIfLt a b f₁ f₂`
      (∀ a b f₁ f₂ w FP memBound mem₀ S₁ S₂ m₁ m₂ out₁ out₂,
        1 ≤ w → FP + a < memBound → FP + b < memBound → memBound < 2 ^ w →
        (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        (mem₀ (FP + a) < mem₀ (FP + b) → FragSpec f₁ w FP memBound mem₀ S₁ m₁ out₁) →
        (¬(mem₀ (FP + a) < mem₀ (FP + b)) → FragSpec f₂ w FP memBound mem₀ S₂ m₂ out₂) →
        if _h : mem₀ (FP + a) < mem₀ (FP + b) then
          FragSpec (fIfLt a b f₁ f₂) w FP memBound mem₀ (S₁ + 15) m₁ out₁
        else
          FragSpec (fIfLt a b f₁ f₂) w FP memBound mem₀ (S₂ + 15) m₂ out₂) ∧
      -- (22) `fWhileLt a b body` (exit rule + step rule supporting data-dependent branching!)
      (∀ a b body w FP memBound mem₀,
        1 ≤ w → FP + a < memBound → FP + b < memBound → memBound < 2 ^ w →
        (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        ¬(mem₀ (FP + a) < mem₀ (FP + b)) →
        FragSpec (fWhileLt a b body) w FP memBound mem₀ 15 1 (fun _ => mem₀)) ∧
      (∀ a b body w FP memBound mem₀ S₁ S₂ (m₁ : ℕ) out₁ (m₂ : Fin m₁ → ℕ)
          (out₂ : ∀ i : Fin m₁, Fin (m₂ i) → (ℕ → ℕ)),
        1 ≤ w → FP + a < memBound → FP + b < memBound → memBound < 2 ^ w →
        (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        mem₀ (FP + a) < mem₀ (FP + b) →
        FragSpec body w FP memBound mem₀ S₁ m₁ out₁ →
        (∀ i : Fin m₁, FragSpec (fWhileLt a b body) w FP memBound (out₁ i) S₂ (m₂ i) (out₂ i)) →
        FragSpec (fWhileLt a b body) w FP memBound mem₀ (15 + S₁ + S₂) (∑ i : Fin m₁, m₂ i)
          (fun idx =>
            let p := (finSigmaFinEquiv (n := m₂)).symm idx
            out₂ p.1 p.2)) ∧
      -- (23) `fGuessRange dst boundVar` (canonical bijection with `Fin b` via `guessBit` + `haltReject`)
      (∀ dst boundVar w FP memBound mem₀,
        1 ≤ w → FP + dst < memBound → FP + boundVar < memBound →
        1 ≤ mem₀ (FP + boundVar) → 2 * mem₀ (FP + boundVar) < 2 ^ w →
        memBound < 2 ^ w → (∀ i, i < memBound → mem₀ i < 2 ^ w) →
        FragSpec (fGuessRange dst boundVar) w FP memBound mem₀
          (35 * (Nat.log 2 (mem₀ (FP + boundVar) + 1) + 2)) (mem₀ (FP + boundVar))
          (fun i => Function.update mem₀ (FP + dst) i.1)) ∧
      -- (24) Top-level execution `fInitRun`: frame init + body + `haltAccept`
      (∀ (f : Frag) (w memBound T S m : ℕ) (D_in : ℕ → BitVec w) (outMem : Fin m → (ℕ → ℕ)),
        1 ≤ w →
        let FP : ℕ := 7 + 4 * (D_in 2).toNat + 16
        let memInit : ℕ → ℕ := fun a =>
          if a = FP + 0 then (D_in 0).toNat
          else if a = FP + 1 then (D_in 1).toNat
          else if a = FP + 2 then (D_in 2).toNat
          else if a = FP + 3 then (D_in 3).toNat
          else if a = FP + 4 then (D_in 4).toNat
          else if a = FP + 5 then (D_in 5).toNat
          else if a = FP + 6 then (D_in 6).toNat
          else (D_in a).toNat
        FP + 7 ≤ memBound → memBound < 2 ^ w → S + 80 ≤ T →
        FragSpec f w FP memBound memInit S m outMem →
        (∀ coins : Fin T → Bool,
          (ramRun (fInitRun f) D_in T coins).1.halted = true ∧
          ∀ a : ℕ, memBound ≤ a →
            (ramRun (fInitRun f) D_in T coins).1.mem a = D_in a) ∧
        ∃ eAcc : { coins : Fin T → Bool // ramAccepts (fInitRun f) T D_in coins = true } ≃ Fin m,
          ∀ (acc : { coins : Fin T → Bool // ramAccepts (fInitRun f) T D_in coins = true })
            (a : ℕ), a < memBound →
            (ramRun (fInitRun f) D_in T acc.1).1.mem a = BitVec.ofNat w (outMem (eAcc acc) a)) := by
  sorry

end SimpleOmega94
