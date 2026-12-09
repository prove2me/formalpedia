-- Prove2me | Theorems.hex_06.hex_93.Thm_DynApproxIdx_Main_fifo_banked_driver
-- name    : DynApproxIdx.Main.fifo_banked_driver
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:43:52.894674+00:00
-- url     : https://prove2.me/theorems/06936634-7a97-5ca1-b00d-51896a71d38f
-- title:
--   Implement the online two-phase FIFO scheduler on explicit sparse memory banks
-- statement:
--   Construct a finite banked program for the two-phase schedule. Use the flush invariant and the data-instruction macros. The live instance forwards query outputs, background copies replay finite jobs in FIFO order, actual coin demands are fresh, and a retiring bank is swept one entry at a time. In addition to operation budgets, bound the occupied cells at every reachable tick by the local current scale for physical address allocation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Appendix A, scheduling and time analysis; explicit online banked intermediate machine and incremental sweeping are formalization details.

import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep
import Definitions.hex_da.hex_8a.Def_DynBrooks_PartialCoinTrace
import Definitions.hex_ce.hex_6e.Def_DynBrooks_BankedSourceData

namespace DynApproxIdx.Main

theorem fifo_banked_driver (c₀ : ℝ) (e₀ cap : ℕ) (hc₀ : 1 < c₀)
    (hdata : DynBrooks.BankDataBlockSpec)
    (hflush : ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ u ≤ σ.length,
      let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[])) :
    ∃ p : ℕ, ∀ (K : ℝ) (d : ℕ) (R : DynBrooks.Program), 0 < K →
    (∀ k : ℕ, 1 ≤ k → ∀ s τ, RestrictedSeq k s τ → ∀ v : ℕ,
      d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ v →
      ∀ (η : ℕ → BitVec v) (i : ℕ), i ≤ τ.length → ∀ state,
      opStart R η [k,s] (τ.map Op.words) i = some state → ∀ a : ℕ,
      (a : ℕ∞) ≤ DynBrooks.time R η state →
      LeReal (usedCells (DynBrooks.run R η state a)) (K * s * scaleWork c₀ e₀ k s)) →
    ∃ (L : DynBrooks.BankProgram) (C H : ℝ) (cw : ℕ), L.direct ∧ 0 ≤ C ∧ 0 ≤ H ∧
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j ≤ σ.length,
      let A := liveScript k σ j
      let B := backgroundScript k σ j
      let s := prefixSize k σ A.start
      let t := prefixSize k σ B.start
      let b := retiringScale k σ B.start
      let q := phaseLength t
      let round := j-1-B.start
      ScriptAdmissible k σ d w (j-1) A → ScriptAdmissible k σ d w (j-1) B →
      ∃ g : DynBrooks.CoinDemand w, DynBrooks.FreshDemand g ∧
        ∀ ω v, DynBrooks.DemandMatches g ω v →
          (∀ i κ pat out, j = i+1 → σ[i]? = some (.qry κ pat) →
            DynBrooks.bankOutput L ω [k] (σ.map Op.words) j = some out →
            opOutput R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length = some out) ∧
          (lanesFinish R k d w v →
            (∃ n, DynBrooks.demandAt g ω n = none) ∧
            DynBrooks.BankTrace L ω [k] (σ.map Op.words) j (fun i z =>
              (z : ℝ) ≤ H*(1+(nAt k σ i : ℝ)+K*(nAt k σ i : ℝ)*scaleWork c₀ e₀ k (nAt k σ i))) ∧
            ∃ m : ℕ, (m : ℝ) ≤ H*(1+b+K*b*scaleWork c₀ e₀ k b) ∧
            ∀ U V Q S T : ℝ, K ≤ U → K ≤ V → 0 ≤ Q →
              ReplayJobBounds R (laneWords A.tag v) k s A.history (K*s) U S →
              ReplayJobBounds R (laneWords B.tag v) k t B.history (K*t) V T →
              (∀ i κ pat, j = i+1 → σ[i]? = some (.qry κ pat) →
                LeReal (opTime R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length) (U+Q)) →
              DynBrooks.BankWithin L ω [k] (σ.map Op.words) j
                (C * logN k σ j ^ p * (1 + (if j=0 then (2:ℝ)^k else 1)*(U+V) + Q +
                  ((sweptSlots m q (round+1) - sweptSlots m q round : ℕ) : ℝ)))
                (C * (1 + (nAt k σ j : ℝ) + S + T + ((m-sweptSlots m q round : ℕ) : ℝ)))) := by sorry

end DynApproxIdx.Main
