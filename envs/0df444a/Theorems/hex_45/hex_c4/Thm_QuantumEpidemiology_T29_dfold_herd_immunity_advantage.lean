-- Prove2me | Theorems.hex_45.hex_c4.Thm_QuantumEpidemiology_T29_dfold_herd_immunity_advantage
-- name    : QuantumEpidemiology.T29_dfold_herd_immunity_advantage
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:20:19.90585+00:00
-- url     : https://prove2.me/theorems/45c43bfe-68b1-55ad-9745-80c594cc61ca
-- title:
--   T29 dfold herd immunity advantage: T29: Exact d-fold herd immunity reduction identity:
-- statement:
--   T29: Exact d-fold herd immunity reduction identity:
--       p_c^cl = (R0 - 1)/R0 vs p_c^{Q,opt} = (R0 - 1)/(d * R0), so d * p_c^{Q,opt} = p_c^cl.
--       Cleared-denominator dose savings: B_cl - B_Q = (d - 1) * s * (1 - 1/R0) > 0 for d >= 2, R0 > 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T29_dfold_herd_immunity_advantage` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L468-L477

theorem QuantumEpidemiology.T29_dfold_herd_immunity_advantage (d s bs g : Int)
    (hd : 2 ≤ d) (hs : 0 < s) (hsup : g < bs) (_hg : 0 < g) :
    s * (bs - g) < d * s * (bs - g) := by sorry
