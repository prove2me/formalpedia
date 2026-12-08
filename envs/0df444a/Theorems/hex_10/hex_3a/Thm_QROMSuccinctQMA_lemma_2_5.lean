-- Prove2me | Theorems.hex_10.hex_3a.Thm_QROMSuccinctQMA_lemma_2_5
-- name    : QROMSuccinctQMA.lemma_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:04:08.485707+00:00
-- url     : https://prove2.me/theorems/103a5c10-37ea-514a-8536-d8f98ab9a8b4
-- title:
--   Lemma 2.5: collision checks on the compressed-oracle database change the √-probability gap by at most 24 t² w 2^{−m}
-- statement:
--   Let A be an algorithm making t queries to the compressed oracle O(D) (finite domain X, output length m) and to a stateful oracle U(D) (unitary, acting on its interface registers and D) with [Π_NoCol, U] = 0 and [Π_q, U] = 0 for every q; let w = TotalMass(A, O(D)). Let A_NoCollision perform {Π_NoCol, I − Π_NoCol} on D before and after each query and output b' = 1 iff all outcomes are Π_NoCol, and, for I ⊆ [t + 1], let A' perform it before the i-th query for i ∈ I (the (t+1)-th "query" is the output step). Then for every computationally unbounded distinguisher D acting on A's registers and D (starting from D = |⊥⟩):
--   |√Pr[b = 1 : O ← A^{O(D),U(D)}, b ← D(O, D)] − √Pr[b ∧ b' = 1 : (b', O) ← A_NoCollision^{O(D),U(D)}, b ← D(O, D)]|² ≤ 24 t² w 2^{−m}, and the same bound holds for A'.
--
--   Differences from the source:
--   - encoding: D(O, D) acts on A's output register O and the database → the distinguisher acts on all of A's registers and D; reason: A may put any of its registers in O, so the class of experiments is the same
--   - encoding: A_NoCollision outputs the bit b' and O → the probability of b ∧ b' = 1 is the norm of the branch kept by the inserted projectors Π_NoCol (`checkAroundQueries`, `checkBeforeQueries`); reason: a branch with outcome I − Π_NoCol gives b' = 0 and contributes nothing to b ∧ b' = 1
--   - encoding: unbounded quantum adversary / distinguisher → unitaries on registers of any finite dimension interleaved with query gates (deferred measurement); the distinguisher an effect 0 ≤ Λ ≤ I on the registers it receives; reason: Lean convention for arbitrary quantum algorithms; Stinespring/Naimark dilation and deferred measurement give the same probabilities
-- source:
--   Chiesa and Hu, Succinct Arguments for QMA in the Quantum Random Oracle Model, arXiv:2609.37429v2, Lemma 2.5, p. 9

import Mathlib
import Definitions.hex_39.hex_8c.Def_QROMSuccinctQMA_Oracle

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

namespace QROMSuccinctQMA

/-- **Lemma 2.5** (arXiv:2609.37429v2, Lemma 2.5, p. 9). Let `A` be an algorithm making `t`
queries to the compressed oracle `O(D)` and to a stateful oracle `U(D)` (interface `J`, state the
database `D`) with `[Π_NoCol, U] = 0` and `[Π_q, U] = 0` for every `q`, and let
`w = TotalMass(A, O(D))`. Let `A_NoCollision` perform `{Π_NoCol, I − Π_NoCol}` on `D` before and
after each query and output `b' = 1` iff every outcome is `Π_NoCol`; for `I ⊆ [t + 1]` let `A'`
perform it before the `i`-th query for `i ∈ I` (the `(t+1)`-th "query" is the output step). For
every distinguisher `D` (an effect on `A`'s registers and `D`),
`|√Pr[b = 1 : A] − √Pr[b ∧ b' = 1 : A_NoCollision]|² ≤ 24 t² w 2^{−m}`, and the same for `A'`. -/
theorem lemma_2_5 {X J R : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (m t : ℕ)
    (U : Matrix (J × DB X m) (J × DB X m) ℂ) (hU : IsUnitary U)
    (hUcol : comm (onSnd (PiNoCol X m)) U = 0) (hUsize : ∀ q : ℕ, comm (onSnd (PiSize X m q)) U = 0)
    (A : OracleAlg Bool ((X × Bits m) × J) R) (hA : A.q = t) (start : Bool × ((X × Bits m) × J) × R)
    (Λ : Matrix ((Bool × ((X × Bits m) × J) × R) × DB X m) ((Bool × ((X × Bits m) × J) × R) × DB X m) ℂ)
    (hΛ : IsEffect Λ) :
    let L := A.steps (pairOracles (compO X m) U)
    let ψ0 := ket (start, (botDB : DB X m))
    let w := massAlong (onFst (selProj false)) L ψ0
    let P : Matrix ((Bool × ((X × Bits m) × J) × R) × DB X m) ((Bool × ((X × Bits m) × J) × R) × DB X m) ℂ := onSnd (PiNoCol X m)
    |Real.sqrt (expect Λ (runSteps L ψ0)) - Real.sqrt (expect Λ (runSteps (checkAroundQueries P L) ψ0))| ^ 2 ≤ 24 * (t : ℝ) ^ 2 * w * (2 : ℝ) ^ (-(m : ℝ)) ∧
    ∀ Is : Finset ℕ, Is ⊆ Finset.Icc 1 (t + 1) →
      |Real.sqrt (expect Λ (runSteps L ψ0)) - Real.sqrt (expect Λ (runSteps (checkBeforeQueries P Is 0 L) ψ0))| ^ 2 ≤ 24 * (t : ℝ) ^ 2 * w * (2 : ℝ) ^ (-(m : ℝ)) := by sorry

end QROMSuccinctQMA
