-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.doubleWindowSqueeze
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:57:06.375689+00:00
-- url     : https://prove2.me/submissions/30aef4b6-be5f-4f91-bb76-43d1561b06c9

import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false

/-- Two successive limiting windows bound a real-valued function at infinity. -/
theorem solution {I J : Type} (lC : Filter I) (lH : Filter J)
    [NeBot lC] [NeBot lH] (q : ℝ → ℝ) (a : ℝ)
    (lo hi : I → ℝ) (ell rr : I → J → ℝ)
    (L R : I → J → ℝ → ℝ)
    (hcL : Tendsto lo lC (nhds a)) (hcR : Tendsto hi lC (nhds a))
    (hhL : ∀ᶠ c in lC, Tendsto (ell c) lH (nhds (lo c)))
    (hhR : ∀ᶠ c in lC, Tendsto (rr c) lH (nhds (hi c)))
    (hlim : ∀ᶠ c in lC, ∀ᶠ h in lH,
      Tendsto (L c h) atTop (nhds (ell c h)) ∧
        Tendsto (R c h) atTop (nhds (rr c h)))
    (hbound : ∀ᶠ c in lC, ∀ᶠ h in lH, ∀ᶠ x in atTop,
      L c h x ≤ q x ∧ q x ≤ R c h x) :
    Tendsto q atTop (nhds a) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨c, hcl, hlimc, hbc, hc⟩ :=
      (hhL.and (hlim.and (hbound.and ((tendsto_order.1 hcL).1 b hb)))).exists
    obtain ⟨h, hl, hb', hlt⟩ :=
      (hlimc.and (hbc.and ((tendsto_order.1 hcl).1 b hc))).exists
    filter_upwards [((tendsto_order.1 hl.1).1 b hlt), hb'] with x hx hq
    exact hx.trans_le hq.1
  · intro b hb
    obtain ⟨c, hcr, hlimc, hbc, hc⟩ :=
      (hhR.and (hlim.and (hbound.and ((tendsto_order.1 hcR).2 b hb)))).exists
    obtain ⟨h, hl, hb', hlt⟩ :=
      (hlimc.and (hbc.and ((tendsto_order.1 hcr).2 b hc))).exists
    filter_upwards [((tendsto_order.1 hl.2).2 b hlt), hb'] with x hx hq
    exact hq.2.trans_lt hx
