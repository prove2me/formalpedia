-- Prove2me | Theorems.hex_35.hex_9d.Thm_PNPMission_sdp_compact_output_spec
-- name    : PNPMission.sdp_compact_output_spec
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:38.276162+00:00
-- url     : https://prove2.me/theorems/359d5976-22bf-538e-9179-c6b617d86c56
-- title:
--   Computable rational solution of the basic SDP relaxation: feasibility and ratio 0.9999
-- statement:
--   For every MAX NAE-3SAT instance $\Psi$ with $m$ clauses on distinct variables, the computable rational matrix `compactSdp` $\Psi$ (seventeen rational ellipsoid level searches, grid rounding of the output and an exact feasibility repair) is a feasible solution of the basic semidefinite relaxation with one vector per literal occurrence, and its relaxed value is at least $\frac{9999}{10000}\,\mathrm{val}(\Psi,\sigma)$ for every assignment $\sigma$. This is the numerical contract of `PNPMission.bhpz_sdp_solver`; the polynomial-time Turing-machine realization is not part of this statement.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpOutputRounding.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_a3.hex_98.Def_PNPMission_SDP_SdpOutputRounding
open Matrix PNP.Gadget PNP.Semantics PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

theorem PNPMission.sdp_compact_output_spec {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    Feasible (compactSdp Ψ) Ψ ∧ ∀ σ : ℕ → Bool,
      (9999/10000:ℚ)*(naeVal Ψ σ:ℚ) ≤ sdpVal (compactSdp Ψ) Ψ := by sorry
