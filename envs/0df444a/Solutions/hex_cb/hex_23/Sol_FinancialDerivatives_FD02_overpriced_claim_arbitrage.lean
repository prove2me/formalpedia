-- Prove2me | solution 1 for FinancialDerivatives.FD02.overpriced_claim_arbitrage
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T00:16:15.473838+00:00
-- url     : https://prove2.me/submissions/fb12d356-8807-4432-9bd0-d54afeb6390f

import Mathlib.Data.Real.Basic
import Definitions.hex_53.hex_94.Def_fd02_TwoStateMarket
import Definitions.hex_5d.hex_1d.Def_fd02_Trade
import Definitions.hex_0e.hex_f0.Def_fd02_terminalPayoff
import Definitions.hex_5c.hex_5a.Def_fd02_Replicates
import Definitions.hex_a0.hex_80.Def_fd02_replicatingTrade
import Definitions.hex_3d.hex_39.Def_fd02_initialCost
import Definitions.hex_00.hex_ab.Def_fd02_riskNeutralUp
import Definitions.hex_06.hex_6d.Def_fd02_riskNeutralValue
import Definitions.hex_51.hex_1d.Def_fd02_NoArbitrage
import Definitions.hex_2b.hex_87.Def_fd02_ClaimNoArbitrage
import Mathlib.Tactic

open FinancialDerivatives.FD02

theorem rep_pay (m : TwoStateMarket) (H : Bool → ℝ) (ω : Bool) :
    terminalPayoff m (replicatingTrade m H) ω = H ω := by
  have hs := m.spot_pos
  have hg := m.growth_pos
  have h : m.up - m.down ≠ 0 := by linarith [m.down_lt_up]
  cases ω <;> simp only [terminalPayoff, replicatingTrade] <;> field_simp <;> ring

theorem rep_cost (m : TwoStateMarket) (H : Bool → ℝ) :
    initialCost m (replicatingTrade m H) = riskNeutralValue m H := by
  have hs := m.spot_pos
  have hg := m.growth_pos
  have h : m.up - m.down ≠ 0 := by linarith [m.down_lt_up]
  simp only [initialCost, replicatingTrade, riskNeutralValue, riskNeutralUp]
  field_simp
  ring

theorem solution (m : TwoStateMarket) (H : Bool → ℝ) (p : ℝ) (hp : riskNeutralValue m H < p) :
  ¬ ClaimNoArbitrage m H p := by
  intro hC
  have hg := m.growth_pos
  set r := replicatingTrade m H
  have hp1 := rep_pay m H true
  have hp0 := rep_pay m H false
  have hc := rep_cost m H
  obtain ⟨h1, -⟩ := hC ⟨r.shares, r.cash + (p - riskNeutralValue m H)⟩ (-1)
    (by simp only [initialCost] at hc ⊢; linarith)
    (by simp only [terminalPayoff] at hp1 ⊢; nlinarith)
    (by simp only [terminalPayoff] at hp0 ⊢; nlinarith)
  simp only [terminalPayoff] at hp1 h1
  nlinarith
