-- Prove2me | solution 1 for PNPMission.sdp_rounding_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T13:32:12.099997+00:00
-- url     : https://prove2.me/submissions/9ff1bcfb-0832-4d50-9e4f-35a531c3fcd4

import Definitions.hex_c7.hex_72.Def_PNPMission_SDP_SdpZwickBridge
open PNP.Gadget PNP.Semantics PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

theorem solution {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hG : WeakGramSpec Ψ G) (σ : ℕ → Bool) :
    (45425457/50000000:ℝ)*(naeVal Ψ σ : ℝ) ≤ analyticValue (preparedMatrix Ψ G) Ψ :=
  PNPMission.BHPZLink.SdpRepair.preparedMatrix_analytic_bound Ψ hd G hG σ
