-- Prove2me | Theorems.hex_12.hex_2c.Thm_MechanismStoppingDualityCore_weitzman_nonanticipating_cost_identity
-- name    : MechanismStoppingDualityCore.weitzman_nonanticipating_cost_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:03:28.966726+00:00
-- url     : https://prove2.me/theorems/122cad31-f958-5d23-8bc1-a6d309662b92
-- title:
--   Weitzman nonanticipating cost identity: **Theorem 6.5 (Non-Anticipating Fair-Cap Cost Replacement & Single-Box Expected Capped Value).**
-- statement:
--   **Theorem 6.5 (Non-Anticipating Fair-Cap Cost Replacement & Single-Box Expected Capped Value).**
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MechanismStoppingDualityCore.weitzman_nonanticipating_cost_identity` from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L2824-L2869

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.weitzman_nonanticipating_cost_identity (dist : List (RatQ × RatQ))
    (σ c wOpen : RatQ)
    (hMass : qEq (distMass dist) qOne)
    (hFairCap : qEq (qSumFin (fun k => qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ))) dist.length) c) :
    qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) c) dist.length)
        (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) (qPosPart (qSub (distVal dist k) σ))) dist.length)
    ∧ qEq (qSumFin (fun k => qMul (distProb dist k) (kappa (distVal dist k) σ)) dist.length)
          (qSub (qSumFin (fun k => qMul (distProb dist k) (distVal dist k)) dist.length) c) := by sorry
