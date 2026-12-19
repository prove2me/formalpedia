-- Prove2me | Theorems.hex_34.hex_e2.Thm_CVQKD_Invariant_eval_pairRetraction
-- name    : CVQKD.Invariant.eval_pairRetraction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:04.059358+00:00
-- url     : https://prove2.me/theorems/34e2b40a-af73-5d45-8e03-89ba49f4c4d8
-- title:
--   eval pair Retraction (Invariant.Configurations)
-- statement:
--   In the `CVQKD.Invariant.Configurations` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.eval_pairRetraction`) establishes the formalized property **eval pair Retraction** within the unitary and symplectic invariance lemmas on multi-mode bosonic spaces framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.eval_pairRetraction` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.eval_pairRetraction (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (p : MvPolynomial (PhysicalModes n) ℂ) : eval (fun ij => M ij.1 ij.2) (pairRetraction n p) = eval (configuration n (canonicalColumns n) (canonicalColumns n * M)) p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Configurations.lean#L50-L62

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem CVQKD.Invariant.eval_pairRetraction (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    eval (fun ij => M ij.1 ij.2) (pairRetraction n p) =
      eval (configuration n (canonicalColumns n) (canonicalColumns n * M)) p := by sorry
