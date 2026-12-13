-- Prove2me | solution 1 for RefractedLevy2010.Bridges.discountRootConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:29:53.640349+00:00
-- url     : https://prove2.me/submissions/750e802e-7e5e-4821-99c1-f97c0c0ff31e

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (qn : ℕ → ℝ) (hn : ∀ n, q ≤ qn n) (hLim : Tendsto qn atTop (𝓝 q))
    (p : ℝ) (pn : ℕ → ℝ) (hp : IsRoot X.ψ q p) (hpn : ∀ n, IsRoot X.ψ (qn n) (pn n)) :
    Tendsto pn atTop (𝓝 p) := by
  have hDom := (Bridges.scalePairRootDomains X δ q hδ hq).1
  have hDomn (n : ℕ) := (Bridges.scalePairRootDomains X δ (qn n) hδ (hq.trans (hn n))).1
  have hp' : Phi X.ψ q = p := hp.csSup_eq
  have hpn' (n : ℕ) : Phi X.ψ (qn n) = pn n := (hpn n).csSup_eq
  have hle (n : ℕ) : p ≤ pn n := by
    by_contra! H
    have hh := ((hDomn n).2 p hp.1.1).1 ((hpn' n).symm ▸ H)
    rw [hp.1.2] at hh
    exact hh.not_ge (hn n)
  rw [tendsto_order]
  refine ⟨fun l hl => Eventually.of_forall (fun n => hl.trans_le (hle n)),?_⟩
  intro u hu
  have hu0 : 0 ≤ u := hp.1.1.trans hu.le
  have huq := (hDom.2 u hu0).1 (hp'.symm ▸ hu)
  filter_upwards [(tendsto_order.mp hLim).2 (X.ψ u) huq] with n hv
  exact (hpn' n) ▸ ((hDomn n).2 u hu0).2 hv
