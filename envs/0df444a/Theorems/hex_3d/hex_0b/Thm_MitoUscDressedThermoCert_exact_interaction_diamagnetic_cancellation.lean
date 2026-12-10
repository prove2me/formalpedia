-- Prove2me | Theorems.hex_3d.hex_0b.Thm_MitoUscDressedThermoCert_exact_interaction_diamagnetic_cancellation
-- name    : MitoUscDressedThermoCert.exact_interaction_diamagnetic_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:33:53.469604+00:00
-- url     : https://prove2.me/theorems/3d0bfe55-894f-5859-be90-47d327d4da7e
-- title:
--   Exact interaction diamagnetic cancellation
-- statement:
--   Theorem 9: Exact Interaction + Diamagnetic Energy Cancellation (<G | H_int + H_{A^2} | G> = 0): At resonance: E_G = (1/2)*(nu_p + nu_m) and E_0^{bare} = w0 + w0*(n_a + n_b) = w0 + (1/2)*(nu_p + nu_m - 2*w0). Cleared (x2): 2*w0 + (nu_p + nu_m - 2*w0) = nu_p + nu_m => interaction + A^2 expectation vanishes identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoUscDressedThermoCert.exact_interaction_diamagnetic_cancellation` from `src/lean/MitoUscDressedThermoCert.lean` (`ARR-2026-038Y5T8GYG9F7TTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gauge-Invariant Dressed Thermodynamics of Ultrastrong-Coupling Mito-Polaritons: Virtual-Photon Passivity, Positive Zero-Point Energy Shifts, and Dipole-vs-Coulo", AIRR.SCIENCE record ARR-2026-038Y5T8GYG9F7TTR, https://airr.science/papers/ARR-2026-038Y5T8GYG9F7TTR/ (DOI: 10.5281/zenodo.24644584) — src/lean/MitoUscDressedThermoCert.lean#L144-L146

theorem MitoUscDressedThermoCert.exact_interaction_diamagnetic_cancellation (nu_p nu_m w0 : Int) :
    (nu_p + nu_m) - (2 * w0 + (nu_p + nu_m - 2 * w0)) = 0 := by sorry
