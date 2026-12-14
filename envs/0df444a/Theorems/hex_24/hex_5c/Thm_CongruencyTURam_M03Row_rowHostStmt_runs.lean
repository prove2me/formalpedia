-- Prove2me | Theorems.hex_24.hex_5c.Thm_CongruencyTURam_M03Row_rowHostStmt_runs
-- name    : CongruencyTURam.M03Row.rowHostStmt_runs
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:46.617844+00:00
-- url     : https://prove2.me/theorems/245ca7b1-db96-5abe-ad47-1274db045103
-- title:
--   Verification of the complete Layer 3 RowSolver host RAM program
-- statement:
--   Verifies rowHostStmt Pval end-to-end: running rowInitStmt, rowPrepStmt, the n+1 strided boxed-value queries, and emitTwoVecStmt emits 2 :: encVec (rowSolveMath T b c) within rowHostCost steps and Bounded B registers.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath
import Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec
import Definitions.hex_8a.hex_40.Def_CongruencyTU_M03RowRam

open Matrix Polynomial CongruencyTU CongruencyTU.M03 CongruencyTU.M03.RowTraceBounds
  CongruencyTURam CongruencyTURam.M03Layout CongruencyTURam.M03Row
set_option autoImplicit false

theorem CongruencyTURam.M03Row.rowHostStmt_runs {B : ℤ} {k n : ℕ} {Y : RowLay k n}
    {T : Matrix (Fin k) (Fin n) ℤ} {b : Fin k → ℤ} {c : Fin n → ℤ}
    {Pval : Program} {pval qval : Polynomial ℕ}
    (ht : T.IsTotallyUnimodular) (hc1 : ∀ j, |c j| ≤ 1)
    (hne : let Wb := Finset.univ.sup fun i : Fin k => (b i).natAbs
      ∃ x, T *ᵥ x ≤ b ∧ ∀ j, |x j| ≤ (n : ℤ) * (Wb : ℤ))
    (hGuest : ∀ (r' N' : ℕ) (A' : Matrix (Fin r') (Fin N') ℤ) (h' : Fin r' → ℤ) (w' : Fin N' → ℤ),
      A'.IsTotallyUnimodular → (∃ z, StdFeasible A' h' z) → StdBounded A' h' →
      let J' := stdInput A' h' w'
      let budget := pval.eval (J'.length + bitSize (encVec h'))
      RunBounded Pval noOracle noCoins J' budget qval 0 ∧
      ∃ z, StdMin A' h' w' z ∧ outputAfter Pval noOracle noCoins J' budget = [w' ⬝ᵥ z])
    (hBinit : Bounded B (initState ([(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec c)).reg)
    (hB0 : 0 ≤ B)
    (hBaddr : (Y.base0 : ℤ) + (Y.stride : ℤ) * (Y.lenJd + 8 : ℕ) ≤ B)
    (hBsim : let J := [(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec c
      (Y.base0 : ℤ) + (Y.stride : ℤ) +
        (Y.stride : ℤ) * (2 ^ qval.eval (dualBitPoly.eval (bitSize J)) + Call.mag Pval) ≤ B)
    (hBval : let Wb := Finset.univ.sup fun i : Fin k => (b i).natAbs
      let U : ℤ := (n : ℤ) * (Wb : ℤ)
      let WuMax : ℤ := (2 : ℤ) ^ (n + 2) + 1
      let UdMax : ℤ := (Y.rp : ℤ) * WuMax
      let HpMax : ℤ := ((1 + n * n + 2 * n : ℕ) : ℤ) * (Wb : ℤ)
      UdMax * ((Y.rp : ℤ) * HpMax) + 4 * (n : ℤ) * WuMax * U + (Y.rp : ℤ) * UdMax + WuMax ≤ B) :
    let J := [(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec c
    let Kmax := pval.eval (dualParamPoly.eval Y.L)
    Runs (Bounded B) (rowHostStmt Pval) (initState J).reg
      (fun r' => Bounded B r' ∧ readBlock r' 0 (r' 0).toNat = 2 :: encVec (TardosLoop.rowSolveMath T b c))
      (rowHostCost Y Pval Kmax) := by sorry
