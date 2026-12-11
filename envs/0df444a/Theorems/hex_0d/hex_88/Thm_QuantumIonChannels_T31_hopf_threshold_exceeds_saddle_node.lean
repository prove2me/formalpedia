-- Prove2me | Theorems.hex_0d.hex_88.Thm_QuantumIonChannels_T31_hopf_threshold_exceeds_saddle_node
-- name    : QuantumIonChannels.T31_hopf_threshold_exceeds_saddle_node
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:13:03.676475+00:00
-- url     : https://prove2.me/theorems/0d88ebdb-1d0b-5af3-9b29-78b23ba211d7
-- title:
--   T31 hopf threshold exceeds saddle node: T31: Hopf excitability threshold lam + 1/tau strictly exceeds 1D saddle-node threshold lam
-- statement:
--   T31: Hopf excitability threshold lam + 1/tau strictly exceeds 1D saddle-node threshold lam.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumIonChannels.T31_hopf_threshold_exceeds_saddle_node` from `lean/QuantumIonChannels.lean` (`ARR-2026-0XZ2Q78ANE90T85B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Neural Ion-Channel Gating and Excitability: Viète-Trisection Firing Thresholds, Dephasing-Triggered Action Potentials, and Global Bendix", AIRR.SCIENCE record ARR-2026-0XZ2Q78ANE90T85B, https://airr.science/papers/ARR-2026-0XZ2Q78ANE90T85B/ — lean/QuantumIonChannels.lean#L407-L410

theorem QuantumIonChannels.T31_hopf_threshold_exceeds_saddle_node (lam_n tau_n D : Int) (_htau : tau_n > 0) (hD : D > 0) :
    lam_n * tau_n < lam_n * tau_n + D := by sorry
