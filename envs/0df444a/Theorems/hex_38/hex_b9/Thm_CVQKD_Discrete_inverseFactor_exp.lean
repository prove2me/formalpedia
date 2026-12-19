-- Prove2me | Theorems.hex_38.hex_b9.Thm_CVQKD_Discrete_inverseFactor_exp
-- name    : CVQKD.Discrete.inverseFactor_exp
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:48.909044+00:00
-- url     : https://prove2.me/theorems/38b906fb-571e-5377-9270-761521fa60c3
-- title:
--   inverse Factor exp (Discrete.CreationFactor)
-- statement:
--   In the `CVQKD.Discrete.CreationFactor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.inverseFactor_exp`) establishes the following result: Equality as operators, with the creation exponential on the left of the diagonal. The zero-dimensional case is included.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.inverseFactor_exp` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.inverseFactor_exp (m : ℕ) (d : ℝ) (w : ℂ) : inverseFactor m d w = levelMatrix (NormedSpace.exp ((-w) • creationMatrix m) * Matrix.diagonal (fun j : Fin m => (Real.sqrt d : ℂ) ^ (j.val + 1)))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/CreationFactor.lean#L83-L94

import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression

noncomputable section
/-! Identification of the explicit finite factor with the matrix exponential
of the truncated creation matrix, in the order used in the score bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.inverseFactor_exp (m : ℕ) (d : ℝ) (w : ℂ) :
    inverseFactor m d w = levelMatrix
      (NormedSpace.exp ((-w) • creationMatrix m) *
        Matrix.diagonal (fun j : Fin m => (Real.sqrt d : ℂ) ^ (j.val + 1))) := by sorry
