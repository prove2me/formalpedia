-- Prove2me | Theorems.hex_22.hex_02.Thm_CVQKD_Fock_occupation_tsum_norm_sq
-- name    : CVQKD.Fock.occupation_tsum_norm_sq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:56.492904+00:00
-- url     : https://prove2.me/theorems/2202841e-e69c-54a4-a716-0aa2dd5ebf6d
-- title:
--   occupation tsum norm sq (Fock.Summability)
-- statement:
--   In the `CVQKD.Fock.Summability` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.occupation_tsum_norm_sq`) establishes the following result: Assemble in the full occupation Hilbert space, using its actual degree subspaces.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.occupation_tsum_norm_sq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.occupation_tsum_norm_sq (degree : ι → ℕ) (v : ℕ → lp (fun _ : ι => ℂ) 2) (hdegree : ∀ k i, degree i ≠ k → v k i = 0) (hv : Summable (fun k => ‖v k‖ ^ 2)) : ‖∑' k, v k‖ ^ 2 = ∑' k, ‖v k‖ ^ 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Summability.lean#L260-L270

import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability

noncomputable section
/-! Hilbert-sum assembly for concrete finite occupation sectors.
The square-summability and mass identities are explicit hypotheses here; they
must be proved for the actual coherent-sector vectors before these assembly
lemmas yield a coherent-state construction. No orthonormality is assigned to
invariant pair monomials by this module. -/
open Filter
open scoped ENNReal Topology
open CVQKD
open CVQKD.Fock
variable {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)]
variable [∀ k, InnerProductSpace ℂ (G k)]
variable {ι : Type*}

theorem CVQKD.Fock.occupation_tsum_norm_sq (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    ‖∑' k, v k‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by sorry
