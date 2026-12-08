-- Prove2me | Theorems.hex_24.hex_41.Thm_KCycleSpectrumSNFCore_coprime_mul_dvd_of_dvd
-- name    : KCycleSpectrumSNFCore.coprime_mul_dvd_of_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T16:41:40.076639+00:00
-- url     : https://prove2.me/theorems/2441bc7a-6109-55ff-a7c3-d017f4fe775f
-- title:
--   Coprime mul dvd of dvd: ! ### Theorem 2: Coprime-Singularity Divisibility Core (Theorem 5.2)
-- statement:
--   ! ### Theorem 2: Coprime-Singularity Divisibility Core (Theorem 5.2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KCycleSpectrumSNFCore.coprime_mul_dvd_of_dvd` from `src/lean/KCycleSpectrumSNFCore.lean` (`ARR-2026-7F5A6A5WXB82Y85R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cy", AIRR.SCIENCE record ARR-2026-7F5A6A5WXB82Y85R, https://airr.science/papers/ARR-2026-7F5A6A5WXB82Y85R/ â€” src/lean/KCycleSpectrumSNFCore.lean#L113-L120

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem KCycleSpectrumSNFCore.coprime_mul_dvd_of_dvd {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by sorry
