-- Prove2me | Theorems.hex_08.hex_95.Thm_CVQKD_Invariant_eval_linearSubstitution
-- name    : CVQKD.Invariant.eval_linearSubstitution
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:36.325627+00:00
-- url     : https://prove2.me/theorems/0895bbe1-91c9-5335-9b05-d770ec0e855c
-- title:
--   eval linear Substitution (Invariant.SecondQuantization)
-- statement:
--   In the `CVQKD.Invariant.SecondQuantization` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.eval_linearSubstitution`) establishes the following result: The transpose is literal: this is the ket convention, not an argument pullback by A.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.eval_linearSubstitution` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.eval_linearSubstitution (A : Matrix M M ℂ) (x : M → ℂ) (p : MvPolynomial M ℂ) : eval x (linearSubstitution A p) = eval (A.transpose.mulVec x) p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/SecondQuantization.lean#L53-L62

import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization

noncomputable section
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem CVQKD.Invariant.eval_linearSubstitution (A : Matrix M M ℂ) (x : M → ℂ)
    (p : MvPolynomial M ℂ) :
    eval x (linearSubstitution A p) = eval (A.transpose.mulVec x) p := by sorry
