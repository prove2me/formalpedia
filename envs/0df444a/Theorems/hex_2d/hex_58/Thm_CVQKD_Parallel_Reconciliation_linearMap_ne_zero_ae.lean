-- Prove2me | Theorems.hex_2d.hex_58.Thm_CVQKD_Parallel_Reconciliation_linearMap_ne_zero_ae
-- name    : CVQKD.Parallel.Reconciliation.linearMap_ne_zero_ae
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:54.820553+00:00
-- url     : https://prove2.me/theorems/2d58d6ae-45c7-5f62-8712-51945d7df701
-- title:
--   linear Map ne zero ae (Parallel.Reconciliation.ReferenceCells)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.ReferenceCells` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Reconciliation.linearMap_ne_zero_ae`) establishes the following result: A nonzero block projection has a null zero locus in the ordinary real Lebesgue measure of the record space. This also handles simultaneous finitely many zero-block exceptions through `ae_all_iff`.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.linearMap_ne_zero_ae` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Reconciliation.linearMap_ne_zero_ae (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Outcome n →ₗ[ℝ] V) (hf : f ≠ 0) : ∀ᵐ y : Outcome n ∂volume, f y ≠ 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/ReferenceCells.lean#L134-L146

import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Gaussian finite announcement cells with their actual scalar integrals.
This module proves a general isometry-transport interface. Its announcements
are explicit input maps: the final protocol instantiation must supply the
literal block map and its almost-everywhere intertwining identity. No
independence under an arbitrary attack or after acceptance is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

theorem CVQKD.Parallel.Reconciliation.linearMap_ne_zero_ae (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Outcome n →ₗ[ℝ] V) (hf : f ≠ 0) :
    ∀ᵐ y : Outcome n ∂volume, f y ≠ 0 := by sorry
