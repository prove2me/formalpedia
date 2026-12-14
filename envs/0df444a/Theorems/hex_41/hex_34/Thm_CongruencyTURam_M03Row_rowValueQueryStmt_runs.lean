-- Prove2me | Theorems.hex_41.hex_34.Thm_CongruencyTURam_M03Row_rowValueQueryStmt_runs
-- name    : CongruencyTURam.M03Row.rowValueQueryStmt_runs
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:40.90926+00:00
-- url     : https://prove2.me/theorems/41347869-2a3a-5062-94ef-2d3e76091f51
-- title:
--   Verification of one boxed optimal-value query via BoundedValueSpec guest
-- statement:
--   Verifies rowValueQueryStmt Pval, which computes Wu, Ud, serializes the dual LP into the current CallS slot, invokes the BoundedValueSpec guest program Pval, extracts vd, and recovers boxedOptVal T b U u in register 37.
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

open Matrix Polynomial CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03Layout CongruencyTURam.M03Row
set_option autoImplicit false

theorem CongruencyTURam.M03Row.rowValueQueryStmt_runs {B : ℤ} {k n : ℕ} {Y : RowLay k n}
    {callBase : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {b : Fin k → ℤ} {c u : Fin n → ℤ} {Wb : ℕ}
    {Pval : Program} {pval qval : Polynomial ℕ} {r : ℕ → ℤ}
    (ht : T.IsTotallyUnimodular) (hc1 : ∀ j, |c j| ≤ 1)
    (hu : u = rowPerturb c ∨ ∃ j₀, u = rowPerturb c + Pi.single j₀ 1)
    (hb : ∀ i, |b i| ≤ (Wb : ℤ))
    (hne : ∃ x, T *ᵥ x ≤ b ∧ ∀ j, |x j| ≤ (n : ℤ) * (Wb : ℤ))
    (hGuest : ∀ (r' N' : ℕ) (A' : Matrix (Fin r') (Fin N') ℤ) (h' : Fin r' → ℤ) (w' : Fin N' → ℤ),
      A'.IsTotallyUnimodular → (∃ z, StdFeasible A' h' z) → StdBounded A' h' →
      let J' := stdInput A' h' w'
      let budget := pval.eval (J'.length + bitSize (encVec h'))
      RunBounded Pval noOracle noCoins J' budget qval 0 ∧
      ∃ z, StdMin A' h' w' z ∧ outputAfter Pval noOracle noCoins J' budget = [w' ⬝ᵥ z])
    (hr : Bounded B r) (hC : RowConsts Y r)
    (h19 : r 19 = (n : ℤ) * (Wb : ℤ))
    (h20 : r 20 = ∑ i : Fin Y.rp, (-boxH T b ((n : ℤ) * (Wb : ℤ))) i)
    (h40 : r 40 = callBase)
    (hAp : MatAt r Y.baseAp 1 (boxA T))
    (hHp : ArrayAt r Y.baseHp 1 (boxH T b ((n : ℤ) * (Wb : ℤ))))
    (hU : ArrayAt r Y.baseU 1 u)
    (hCS : ArrayAt r Y.baseCS 1 (fun j : Fin Y.Np => ∑ l : Fin Y.rp, boxA T l j))
    (hZeroSlot : ∀ m, 3 + Y.rd * Y.Nd + Y.rd + Y.Nd ≤ m → r (callBase + Y.stride * m) = 0)
    (hBaseHi : Y.base0 ≤ callBase)
    (hB0 : 0 ≤ B) (hB1 : (1 : ℤ) ≤ B)
    (hBaddr : (callBase : ℤ) + (Y.stride : ℤ) * (3 + Y.rd * Y.Nd + Y.rd + Y.Nd : ℕ) ≤ B)
    (hBsim : let U : ℤ := (n : ℤ) * (Wb : ℤ)
      let Ap := boxA T
      let hp := boxH T b U
      let wp := boxW (k := k) u
      let Wu : ℕ := Finset.univ.sup fun j : Fin Y.Np => (wp j).natAbs
      let Ud : ℤ := (Y.rp : ℤ) * (Wu : ℤ)
      let Jd := stdInput (boxA Apᵀ) (boxH Apᵀ wp Ud) (boxW (k := Y.Np) (-hp))
      (callBase : ℤ) + (Y.stride : ℤ) * (2 ^ qval.eval (bitSize Jd) + Call.mag Pval) ≤ B)
    (hBval : let U : ℤ := (n : ℤ) * (Wb : ℤ)
      let WuMax : ℤ := (2 : ℤ) ^ (n + 2) + 1
      let UdMax : ℤ := (Y.rp : ℤ) * WuMax
      let HpMax : ℤ := ((1 + n * n + 2 * n : ℕ) : ℤ) * (Wb : ℤ)
      UdMax * ((Y.rp : ℤ) * HpMax) + 4 * (n : ℤ) * WuMax * U + (Y.rp : ℤ) * UdMax + WuMax ≤ B) :
    let U : ℤ := (n : ℤ) * (Wb : ℤ)
    let Ap := boxA T
    let hp := boxH T b U
    let wp := boxW (k := k) u
    let Wu : ℕ := Finset.univ.sup fun j : Fin Y.Np => (wp j).natAbs
    let Ud : ℤ := (Y.rp : ℤ) * (Wu : ℤ)
    let Jd := stdInput (boxA Apᵀ) (boxH Apᵀ wp Ud) (boxW (k := Y.Np) (-hp))
    let K := pval.eval (Jd.length + bitSize (encVec (boxH Apᵀ wp Ud)))
    Runs (Bounded B) (rowValueQueryStmt Pval) r
      (fun r' => Bounded B r' ∧ r' 37 = TardosLoop.boxedOptVal T b U u ∧
        ∀ y, (y ≤ 32 ∨ y = 38 ∨ y = 39 ∨ y = 40 ∨ y = 47 ∨
          (61 < y ∧ ¬ CallS.InReg Y.stride callBase y)) → r' y = r y)
      (rowQueryCost Y Pval K) := by sorry
